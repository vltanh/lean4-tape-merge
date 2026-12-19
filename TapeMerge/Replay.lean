module

public import TapeMerge.Finite
public meta import Lean.Elab.Command

/-!
# Elaborating finite comparison certificates

Each line gives a claim number, its lengths, endpoint triples and score.
The next field selects a terminal rule, a voluntary move, or a list of row intervals.
An interval records its last row and the references for the low and high answers.
A zero suffix reference denotes an uncut answer.

The elaborator builds an application of a proved rule for each claim. It supplies
reflexivity at true for the numerical tests, so the kernel must reduce all of them.
-/

public meta section
namespace TapeMerge.Replay
open Lean Elab Command

def name (id : Nat) := Name.str `TapeMerge.Tables ("s" ++ toString id)

def yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

def both (p q hp hq : Expr) := mkApp4 (mkConst ``And.intro) p q hp hq

def lookup (env : Environment) (id : Nat) : CommandElabM (Expr × Expr) := do
  let n := name id
  let some ci := env.find? n | throwError "unknown claim {id}"
  return (ci.type.appArg!, mkConst n)

def move (env : Environment) (i j : Nat) : CommandElabM (Expr × Expr) := do
  let (p, hp) ← lookup env i
  if j == 0 then return (mkApp (mkConst ``Move.one) p, hp)
  let (q, hq) ← lookup env j
  return (mkApp2 (mkConst ``Move.pair) p q, both (mkApp (mkConst ``State.Holds) p)
    (mkApp (mkConst ``State.Holds) q) hp hq)

def rows (env : Environment) (xs : List Nat) : CommandElabM (Expr × Expr) := do
  match xs with
  | [] => return (mkApp (mkConst ``List.nil [0]) (mkConst ``Row), mkConst ``True.intro)
  | stop :: i :: j :: k :: l :: rest =>
    let (rs, h) ← rows env rest
    let (lo, hlo) ← move env i j
    let (hi, hhi) ← move env k l
    let r := mkApp3 (mkConst ``Row.mk) (mkRawNatLit stop) lo hi
    let a := mkApp (mkConst ``Move.Holds) lo
    let b := mkApp (mkConst ``Move.Holds) hi
    let c := mkApp (mkConst ``Rows.Hold) rs
    return (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Row) r rs,
      both a (mkApp2 (mkConst ``And) b c) hlo (both b c hhi h))
  | _ => throwError "incomplete row interval"

def claim (xs : List Nat) : CommandElabM Unit := do
  let id :: m :: n :: e :: i :: j :: f :: k :: l :: s :: op :: args := xs
    | throwError "incomplete claim"
  let edge := fun a b c => mkApp3 (mkConst ``Edge.mk) (mkRawNatLit a) (mkRawNatLit b) (mkRawNatLit c)
  let p := mkApp5 (mkConst ``State.mk) (mkRawNatLit m) (mkRawNatLit n)
    (edge e i j) (edge f k l) (mkRawNatLit s)
  let env ← getEnv
  let proof ← match op, args with
    | 0, [] => pure (mkApp2 (mkConst ``State.pure) p yes)
    | 1, [d] => pure (mkApp3 (mkConst ``State.alt) p (mkRawNatLit d) yes)
    | 2, [a] => do
      let (q,h) ← lookup env a
      pure (mkApp3 (mkConst ``State.Holds.flip) q h yes)
    | 3, [a,b] => do
      let (r,h) ← move env a b
      pure (mkApp4 (mkConst ``State.voluntary) p r h yes)
    | 4, rest => do
      let (rs,h) ← rows env rest
      pure (mkApp4 (mkConst ``State.cert) p rs h yes)
    | _, _ => throwError "malformed deduction {id}"
  liftCoreM <| addDecl (.thmDecl { name := name id, levelParams := [], type := mkApp (mkConst ``State.Holds) p, value := proof })

elab "merge_table " data:str : command => do
  for line in data.getString.splitOn "\n" do
    unless line.isEmpty do
      claim (← (line.splitOn " ").mapM fun s => do
        let some x := s.toNat? | throwError "expected a natural number, got {s}"
        pure x)

end TapeMerge.Replay
