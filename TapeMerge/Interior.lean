module

public import TapeMerge.Band

/-!
# Interior rows of the affine induction

For a pivot of ranks x,y, write z = 19y − 31x. The child excesses are z
and the parent's excess plus 19 minus z. Each allocation of deficits
therefore yields an interval of admissible z. Width 18 covers the rounding
cost and span 68 lets two cuts on consecutive rows cover every column.
-/

@[expose] public section

namespace TapeMerge

namespace Interior

def lower (f r : Band) : ℤ := max (-114) (f.w + 19 - r.w)

def upper (l : Band) : ℤ := min 171 l.w

def allocation (f l r : Band) : Bool :=
  decide (l.a = f.a) && decide (r.b = f.b) &&
  decide (l.b = ⟨1,0,0⟩) && decide (r.a = ⟨1,0,0⟩) &&
  l.gap ≤ 5 && r.gap ≤ 5 && l.d + r.d ≤ f.d + 1 && lower f r + 18 ≤ upper l

def edge (a : Edge) : Bool := a.i ≤ 27 && (a.j == 0 || 1 ≤ a.i)

def cut (l r : Band) (m n x y : ℕ) : Move :=
  .pair (l.atSize x y) (r.atSize (m - x) (n + 1 - y))

private theorem lengths {m n x y : ℕ} (hm : 56 ≤ m)
    (hn : 31 * m ≤ 19 * n + 110) (hx : 27 ≤ x) (hx' : 2 * x ≤ m + 1)
    (lo : -114 ≤ 19 * (y : ℤ) - 31 * x) (hi : 19 * (y : ℤ) - 31 * x ≤ 171) :
    27 ≤ m - x ∧ x + 5 ≤ y ∧ m - x + 5 ≤ n + 1 - y := by
  by_cases hs : m ≤ 57
  · by_cases h : m = 56
    · have : y ≤ 54 := by omega
      have : 86 ≤ n := by omega
      omega
    · have : y ≤ 56 := by omega
      have : 88 ≤ n := by omega
      omega
  · omega

private theorem valid {f l r : Band} {m n x y : ℕ}
    (ga : edge f.a = true) (gb : edge f.b = true) (ok : allocation f l r = true)
    (hl : l.IH m n) (hr : r.IH m n) (hf : f.fits m n)
    (hm : 56 ≤ m) (hn : 31 * m ≤ 19 * n + 110) (hx : 27 ≤ x) (hx' : 2 * x ≤ m + 1)
    (lo : lower f r ≤ 19 * (y : ℤ) - 31 * x)
    (hi : 19 * (y : ℤ) - 31 * x ≤ upper l) :
    (cut l r m n x y).Holds ∧
    (cut l r m n x y).check (f.atSize m n) ((f.atSize m n).s - 1) = true := by
  simp only [allocation, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨la, rb⟩, lb⟩, ra⟩, gl⟩, gr⟩, d⟩, _⟩ := ok
  unfold lower at lo
  unfold upper at hi
  obtain ⟨hu, hy, hv⟩ := lengths (y := y) hm hn hx hx' (by omega) (by omega)
  constructor
  · unfold Band.fits at hf
    exact ⟨hl x y (by omega) ⟨by omega, by omega, by omega⟩,
      hr (m - x) (n + 1 - y) (by omega) ⟨by omega, by omega, by omega⟩⟩
  · simp only [edge, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ga gb
    have ha : f.a.i ≤ x := by omega
    have hb : f.b.i ≤ m - x := by omega
    have pg : (f.atSize m n).good = true := by
      unfold Band.atSize
      simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor <;> omega
    simp only [Move.check, pg, Bool.true_and]
    simp only [Move.shared, Move.first, Move.last, Move.floor, Move.rFloor,
      cut, Move.left, Move.right, State.good, Band.atSize, la, rb, lb, ra,
      ite_eq_left ha, ite_eq_left hb, ite_eq_right (show x ≠ 0 by omega),
      ite_eq_right (show m - x ≠ 0 by omega), Edge.floor, Nat.le_refl, ite_true,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    simp only [true_or, true_and, and_true]
    repeat' first | apply And.intro | omega

end Interior

open Interior

/-- The allocations l,r and L,R apply respectively at x=i and x=i−1. -/
def interiorCheck (f l r L R : Band) : Bool :=
  edge f.a && edge f.b && allocation f l r && allocation f L R && lower f r + 68 ≤ upper L

/-- The common pivot lets the two answers meet even after integral rounding. -/
theorem interior {f l r L R : Band} {m n i j : ℕ}
    (ok : interiorCheck f l r L R = true)
    (hl : l.IH m n) (hr : r.IH m n) (hL : L.IH m n) (hR : R.IH m n)
    (hf : f.fits m n) (hm : 56 ≤ m) (hn : 31 * m ≤ 19 * n + 110)
    (hi : 28 ≤ i) (hi' : 2 * i ≤ m + 1) (hj : 1 ≤ j) (hj' : j ≤ n) :
    (f.atSize m n).answers i j := by
  simp only [interiorCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ga, gb⟩, p⟩, q⟩, span⟩ := ok
  have wp : lower f r + 18 ≤ upper l := by
    simp only [allocation, Bool.and_eq_true, decide_eq_true_eq] at p
    exact p.2
  have wq : lower f R + 18 ≤ upper L := by
    simp only [allocation, Bool.and_eq_true, decide_eq_true_eq] at q
    exact q.2
  have bound : -114 ≤ lower f r := by unfold lower; omega
  let y := ((31 * (i : ℤ) + lower f r + 18) / 19).toNat
  let Y := ((31 * ((i - 1 : ℕ) : ℤ) + upper L) / 19).toNat
  by_cases hy : y < j
  · obtain ⟨hold, check⟩ := Interior.valid (x := i) (y := y) ga gb p hl hr hf hm hn
      (by omega) hi' (by dsimp [y]; omega) (by dsimp [y]; omega)
    right
    apply Move.high (stop := i) hold check (by omega) le_rfl (by dsimp [Band.atSize]; omega)
    unfold Move.rFloor
    rw [ite_eq_right (show ¬ (f.atSize m n).m + 1 - i ≤ (cut l r m n i y).right.m by
      dsimp [Band.atSize, cut, Move.right]
      omega)]
    dsimp [Band.atSize, cut, Move.left, Move.right]
    omega
  · have hyY : y + 1 ≤ Y := by dsimp [y, Y]; omega
    obtain ⟨hold, check⟩ := Interior.valid (x := i - 1) (y := Y) ga gb q hL hR hf hm hn
      (by omega) (by omega) (by dsimp [Y]; omega) (by dsimp [Y]; omega)
    left
    apply Move.low (start := i) hold check (by omega) le_rfl (by dsimp [Band.atSize]; omega)
    unfold Move.floor
    rw [ite_eq_right (show ¬ i ≤ (cut L R m n (i - 1) Y).left.m by
      dsimp [Band.atSize, cut, Move.left]
      omega)]
    dsimp [Band.atSize, cut, Move.left, Move.right]
    have : Y ≤ n := by
      have hu : upper L ≤ 171 := by unfold upper; omega
      dsimp [Y]
      omega
    omega

end TapeMerge
