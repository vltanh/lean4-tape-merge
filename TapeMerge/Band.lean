module

public import TapeMerge.Finite

@[expose] public section

namespace TapeMerge

/-- Endpoint conditions, total deficit, affine intercept and minimum length difference. -/
structure Band where
  a : Edge
  b : Edge
  d : ℕ
  w : ℤ
  gap : ℕ
deriving DecidableEq, Repr

def Band.atSize (f : Band) (m n : ℕ) : State :=
  ⟨m, n, f.a, f.b, m + n - 1 - f.d⟩

def Band.fits (f : Band) (m n : ℕ) : Prop :=
  26 ≤ m ∧ m + f.gap ≤ n ∧ 19 * (n : ℤ) ≤ 31 * m + f.w

def Band.flip (f : Band) : Band := ⟨f.b, f.a, f.d, f.w, f.gap⟩

def State.answers (p : State) (i j : ℕ) : Prop :=
  Score p.m p.n (fun w => p.pub w ∧ j ≤ w i) p.priv (p.s - 1) ∨
  Score p.m p.n (fun w => p.pub w ∧ w i < j) p.priv (p.s - 1)

def Band.IH (f : Band) (m n : ℕ) : Prop :=
  ∀ u v, u + v < m + n → f.fits u v → (f.atSize u v).Holds

end TapeMerge
