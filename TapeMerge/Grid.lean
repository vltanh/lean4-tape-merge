module

public import TapeMerge.Band
public import TapeMerge.Replay

/-!
# Reading the boundary of the induction

For each first length the required second lengths form an integer interval.
The interval bounds depend on the band, so a reference to a finite score must
check both its coordinates and its deficit. The upper limits are exclusive.
-/

@[expose] public section
namespace TapeMerge

structure Window where
  lo : ℕ → ℕ
  stop : ℕ → ℕ
  demand : ℕ → ℕ → State

def Window.Cells (g : Window) (m start : ℕ) : Prop :=
  ∀ n, start ≤ n → n < g.stop m → (g.demand m n).Holds

def Window.All (g : Window) (first last : ℕ) : Prop :=
  ∀ m, first ≤ m → m < last → g.Cells m (g.lo m)

theorem Window.empty (g : Window) (m n : ℕ) (h : decide (g.stop m ≤ n) = true) :
    g.Cells m n := by
  have := of_decide_eq_true h
  intro v hv hv'
  omega

theorem Window.cell (g : Window) (m n : ℕ) (s : State) (hs : s.Holds)
    (h : (Move.one s).check (g.demand m n) (g.demand m n).s = true)
    (rest : g.Cells m (n+1)) : g.Cells m n := by
  intro v hv hv'
  by_cases he : n = v
  · subst v
    exact State.voluntary _ (.one s) hs h
  · exact rest v (by omega) hv'

theorem Window.stopRows (g : Window) (k : ℕ) : g.All k k := by
  intro m hm hm'
  omega

theorem Window.row (g : Window) (m last : ℕ) (first : g.Cells m (g.lo m))
    (rest : g.All (m+1) last) : g.All m last := by
  intro u hu hu'
  by_cases he : m = u
  · subst u
    exact first
  · exact rest u (by omega) hu'

def Band.window (f : Band) : Window :=
  ⟨fun m => max (m + f.gap) ((31*m+18-110)/19),
   fun m => (31*m + f.w).toNat / 19 + 1, f.atSize⟩

def Band.Base (f : Band) : Prop :=
  ∀ m n, f.fits m n → 31*m ≤ 19*n+110 → m < 56 → (f.atSize m n).Holds

theorem Band.base (f : Band) (h : f.window.All 26 56) : f.Base := by
  intro m n hf hn hm
  obtain ⟨hm', hgap, he⟩ := hf
  apply h m hm' hm n
  · simp only [window]
    omega
  · simp only [window]
    omega

end TapeMerge

public meta section
namespace TapeMerge.Replay
open Lean Elab Command

/-- Construct a nested application of the interval rules from a list of claim numbers. -/
elab "merge_grid " decl:ident " : " grid:term " from " first:num " to " last:num " by " data:str : command => do
  let g ← liftTermElabM do Term.elabTermAndSynthesize grid (some (mkConst ``Window))
  let top := mkRawNatLit last.getNat
  let env ← getEnv
  let mut proof := mkApp2 (mkConst ``Window.stopRows) g top
  let lines := data.getString.trimAscii.toString.splitOn "\n"
  unless lines.length + first.getNat == last.getNat do throwError "wrong interval height"
  for line in lines.reverse do
    let tokens ← (line.splitOn " ").mapM fun s => do
      let some x := s.toInt? | throwError "expected an integer, got {s}"
      pure x
    let m :: n :: ids := tokens | throwError "missing interval"
    let u := mkRawNatLit m.toNat
    let mut i := n.toNat + ids.length
    let mut row := mkApp4 (mkConst ``Window.empty) g u (mkRawNatLit i) yes
    for id in ids.reverse do
      i := i - 1
      let (s,h) ← lookup env id.natAbs
      let (s,h) := if id < 0 then
        (mkApp (mkConst ``State.flip) s, mkApp3 (mkConst ``State.Holds.flip) s h yes) else (s,h)
      row := mkApp7 (mkConst ``Window.cell) g u (mkRawNatLit i) s h yes row
    proof := mkApp5 (mkConst ``Window.row) g u top row proof
  let typ := mkApp3 (mkConst ``Window.All) g (mkRawNatLit first.getNat) top
  let nm := (← getCurrNamespace) ++ decl.getId
  liftCoreM <| addDecl (.thmDecl { name := nm, levelParams := [], type := typ, value := proof })

end TapeMerge.Replay
