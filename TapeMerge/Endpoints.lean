module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace TapeMerge

/-- Appendix C, the sufficient endpoint at slope 31/19. -/
def L19 (m : ℕ) : ℕ :=
  (31*m+11)/19 - (if m = 7 ∨ m = 9 ∨ m = 12 ∨ m = 15 then 1 else 0) +
    (if m = 2 ∨ m = 18 ∨ m = 21 then 1 else 0)

/-- Appendix C, the sufficient endpoint at slope 13/8. -/
def L8 (m : ℕ) : ℕ :=
  (13*m+6)/8 - (if m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 12 ∨ m = 15 then 1 else 0)

end TapeMerge
