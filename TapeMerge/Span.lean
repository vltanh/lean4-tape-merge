module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Ring

/-!
# Exact rounding criterion for adjacent shared cuts

Row arithmetic takes place over the integers. Conditions on the lengths
of the two subproblems belong to the application of the criterion.
-/

public section

namespace TapeMerge

private theorem worstRow {P Q : ℤ} (hp : 0 < P) (cop : IsCoprime Q P) (L : ℤ) :
    ∃ i k : ℤ, 1 ≤ i ∧ Q * i + L = P * k + 1 := by
  obtain ⟨a, b, hab⟩ := cop
  let x := a * (1 - L)
  refine ⟨x % P + P, Q * (1 - x / P) - b * (1 - L), ?_, ?_⟩
  · have := Int.emod_nonneg x (by omega : P ≠ 0)
    omega
  · rw [show x % P = x - P * (x / P) by have := Int.emod_add_mul_ediv x P; omega]
    calc
      _ = P * (Q * (1 - x / P) - b * (1 - L)) + (a * Q + b * P) * (1 - L) + L := by
        dsimp [x]
        ring
      _ = _ := by rw [hab]; ring

private theorem roundDown {P : ℤ} (hp : 0 < P) (a : ℤ) :
    a - (P - 1) ≤ P * (a / P) ∧ P * (a / P) ≤ a := by
  have := Int.emod_nonneg a (by omega : P ≠ 0)
  have := Int.emod_lt_of_pos a hp
  have := Int.emod_add_mul_ediv a P
  omega

/-- **Two-cut span lemma** (`span`). In row i the first shared cut at i
answers j > y, and the second at i − 1 answers j < Y. Each interval in S
permits the excess of either cut to lie between its endpoints. -/
theorem span {P Q L U : ℤ} {S : Set (ℤ × ℤ)}
    (hp : 0 < P) (_hq : 0 < Q) (cop : IsCoprime Q P)
    (wide : ∀ ab ∈ S, P - 1 ≤ ab.2 - ab.1)
    (hmin : IsLeast (Prod.fst '' S) L) (hmax : IsGreatest (Prod.snd '' S) U) :
    (∀ i : ℤ, 1 ≤ i → ∃ y Y : ℤ,
      (∃ ab ∈ S, ab.1 ≤ P * y - Q * i ∧ P * y - Q * i ≤ ab.2) ∧
      (∃ ab ∈ S, ab.1 ≤ P * Y - Q * (i - 1) ∧ P * Y - Q * (i - 1) ≤ ab.2) ∧
      ∀ j : ℤ, y < j ∨ j < Y) ↔ Q + 2 * P - 1 ≤ U - L := by
  constructor
  · intro cover
    obtain ⟨i, k, hi, hk⟩ := worstRow hp cop L
    obtain ⟨y, Y, ⟨ab, hab, lo, _⟩, ⟨cd, hcd, _, hi'⟩, h⟩ := cover i hi
    have hL : L ≤ ab.1 := hmin.2 ⟨ab, hab, rfl⟩
    have hU : cd.2 ≤ U := hmax.2 ⟨cd, hcd, rfl⟩
    have hky : k < y := Int.lt_of_mul_lt_mul_left (by omega : P * k < P * y) hp.le
    have := h y
    have hY := Int.mul_le_mul_of_nonneg_left (show k + 2 ≤ Y by omega) hp.le
    rw [Int.mul_add] at hY
    rw [Int.mul_sub, Int.mul_one] at hi'
    omega
  · intro h i _
    obtain ⟨ab, hab, hL⟩ := hmin.1
    obtain ⟨cd, hcd, hU⟩ := hmax.1
    have hl := wide ab hab
    have hu := wide cd hcd
    have hy := roundDown hp (Q * i + L + P - 1)
    have hY := roundDown hp (Q * (i - 1) + U)
    refine ⟨(Q * i + L + P - 1) / P, (Q * (i - 1) + U) / P,
      ⟨ab, hab, by omega, by omega⟩, ⟨cd, hcd, by omega, by omega⟩, ?_⟩
    intro j
    by_cases hj : (Q * i + L + P - 1) / P < j
    · exact .inl hj
    · right
      have ht := Int.mul_le_mul_of_nonneg_left (show j ≤ (Q * i + L + P - 1) / P by omega) hp.le
      apply Int.lt_of_mul_lt_mul_left _ hp.le
      rw [Int.mul_sub Q i 1, Int.mul_one] at hY ⊢
      omega

end TapeMerge
