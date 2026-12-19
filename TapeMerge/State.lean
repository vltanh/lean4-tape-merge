module

public import TapeMerge.Defs

@[expose] public section

namespace TapeMerge

/-- Private endpoint requirement and public comparison in coordinates from this end.
A zero column means there is no public comparison. -/
structure Edge where
  bit : ℕ
  i : ℕ
  j : ℕ
deriving DecidableEq, Repr

/-- A rectangle with endpoint conditions and a target for further comparisons. -/
structure State where
  m : ℕ
  n : ℕ
  a : Edge
  b : Edge
  s : ℕ
deriving DecidableEq, Repr

def Edge.floor (a : Edge) (i : ℕ) := if a.i ≤ i then a.j else 0

def State.pub (p : State) (w : Word) : Prop :=
  Valid p.m p.n w ∧ (p.a.j > 0 → p.a.j ≤ w p.a.i) ∧
  (p.b.j > 0 → w (p.m+1-p.b.i) + p.b.j ≤ p.n)

def State.priv (p : State) (w : Word) : Prop :=
  0 < p.m → p.a.bit ≤ w 1 ∧ w p.m + p.b.bit ≤ p.n

def State.Holds (p : State) : Prop := Score p.m p.n p.pub p.priv p.s

def State.flip (p : State) : State := ⟨p.m, p.n, p.b, p.a, p.s⟩

def State.good (p : State) : Bool :=
  (p.a.j == 0 || (1 ≤ p.a.i && p.a.i ≤ p.m)) &&
  (p.b.j == 0 || (1 ≤ p.b.i && p.b.i ≤ p.m))

end TapeMerge
