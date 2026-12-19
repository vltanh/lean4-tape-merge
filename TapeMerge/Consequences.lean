module

public import TapeMerge.Rate
public import TapeMerge.Endpoints
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Consequences of the sufficient endpoint and savings bounds

The integer endpoint dominates the affine regions, with the small lengths
handled by its correction terms. The savings bound extends to a larger range
by monotonicity in the length of the second list.
-/

public section

namespace TapeMerge

theorem L8_le_L19 (m : ℕ) : L8 m ≤ L19 m := by
  by_cases h : m < 26
  · interval_cases m <;> decide
  unfold L8 L19
  split_ifs <;> omega

section Endpoint

variable (endpt : ∀ m n : ℕ, 1 ≤ m → m ≤ n → n ≤ L19 m → Optimum m n (m + n - 1))

include endpt

/-- Appendix C, sufficient endpoint with denominator eight. -/
theorem endpoint8 (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : n ≤ L8 m) :
    Optimum m n (m + n - 1) :=
  endpt m n hm hn (h.trans (L8_le_L19 m))

/-- **Theorem 1** (`result`), including the all-size intercept. -/
theorem optimum31 (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 19 * n ≤ 31 * m + 5) :
    Optimum m n (m + n - 1) := by
  apply endpt m n hm hn
  unfold L19
  split_ifs <;> omega

/-- **Theorem 1** (`result`), larger intercept for m ≥ 15. -/
theorem optimum31_large (m n : ℕ) (hm : 15 ≤ m) (hn : m ≤ n)
    (h : 19 * n ≤ 31 * m + 8) : Optimum m n (m + n - 1) := by
  apply endpt m n (by omega) hn
  unfold L19
  split_ifs <;> omega

/-- **Theorem 8**, the 13/8 interval at every positive length. -/
theorem optimum13 (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 8 * n ≤ 13 * m) :
    Optimum m n (m + n - 1) :=
  optimum31 endpt m n hm hn (by omega)

/-- **Theorem 8**, enlarged interval for m ≥ 15. -/
theorem optimum13_large (m n : ℕ) (hm : 15 ≤ m) (hn : m ≤ n)
    (h : 8 * n ≤ 13 * m + 4) : Optimum m n (m + n - 1) :=
  optimum31_large endpt m n hm hn (by omega)

/-- Section 6.1, adding one to the elementary intercept. -/
theorem one_more_key (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 5 * n ≤ 8 * m + 3)
    (he : (m, n) ≠ (9, 15)) : Optimum m n (m + n - 1) := by
  apply endpt m n hm hn
  simp only [ne_eq, Prod.mk.injEq] at he
  unfold L19
  split_ifs <;> omega

/-- **Theorem 3** (`main`), the 8/5 interval. -/
theorem optimum8 (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 5 * n ≤ 8 * m + 2) :
    Optimum m n (m + n - 1) :=
  one_more_key endpt m n hm hn (by omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)

/-- Section 6.5. Once the final lengths are p and N − p, all interleavings
need to be distinguished at that merge. -/
theorem final_merge (p N : ℕ) (hp : 16 ≤ p) (hl : 2 * p ≤ N)
    (hu : N ≤ p + (31 * p + 8) / 19) : Optimum p (N - p) (N - 1) := by
  simpa only [Nat.add_sub_of_le (show p ≤ N by omega)] using
    optimum31_large endpt p (N - p) (by omega) (by omega) (by omega)

/-- Numerical instances from the introduction, Section 6 and Appendix C. -/
theorem endpoint_examples :
    M 95 155 = 249 ∧ M 100 160 = 259 ∧ M 128 208 = 335 ∧ M 128 209 = 336 ∧
    M 1000 1632 = 2631 :=
  ⟨(optimum31 endpt 95 155 (by decide) (by decide) (by decide)).eq_M,
    (optimum8 endpt 100 160 (by decide) (by decide) (by decide)).eq_M,
    (final_merge endpt 128 336 (by decide) (by decide) (by decide)).eq_M,
    (final_merge endpt 128 337 (by decide) (by decide) (by decide)).eq_M,
    (endpt 1000 1632 (by decide) (by decide) (by decide)).eq_M⟩

theorem exact_ray (t : ℕ) (ht : 1 ≤ t) : M (19 * t) (31 * t) = 50 * t - 1 := by
  rw [(optimum31 endpt (19*t) (31*t) (by omega) (by omega) (by omega)).eq_M]
  omega

end Endpoint

/-- Any depth-22 tree for lengths nine and fifteen gives a finite saving at 5/3. -/
theorem rho0_le_five_thirds (h : CanMerge 9 15 22) : rho0 ≤ 5 / 3 := by
  have h' := (M_optimum 9 15).2 _ h
  have h'' := rho0_le_of_saving (m := 9) (n := 15) (by decide) (by decide) (by omega)
  exact h''.trans (by norm_num)

section Savings

variable (extra : ∀ m n : ℕ, 1 ≤ m → m ≤ n → 36 * n ≤ 77 * m →
  m + n - 1 - M m n ≤ (8 * (19 * n - (31 * m + (if m < 16 then 5 else 11))) + 346) / 347)

include extra

/-- **Proposition 9** (`linear`). Saving at positive excess through slope 25/12. -/
theorem savings206 (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n)
    (hu : 12 * n ≤ 25 * m) (he : 31 * m < 19 * n) :
    m + n - 1 - M m n ≤ 5 * ((19 * n - 31 * m) / 206) + 5 := by
  have h := extra m n hm hn (by omega)
  split_ifs at h <;> omega

/-- **Corollary 7** (`saving`). The comparison budget of a shorter merge applies
to longer second lists by monotonicity. -/
theorem savings17 (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n)
    (hu : 6 * n ≤ 13 * m) (he : 8 * m + 2 < 5 * n) :
    m + n - 1 - M m n ≤
      2 * ((5 * n - 8 * m) / 17) + 1 + (if 13 ≤ (5 * n - 8 * m) % 17 then 1 else 0) := by
  let v := min n (77 * m / 36)
  have h := extra m v hm (by omega) (by omega)
  have h' := M_mono (m := m) le_rfl (show v ≤ n by omega)
  by_cases hs : m < 16
  · dsimp [v] at h h'
    interval_cases m <;> split_ifs at * <;> omega
  split_ifs at * <;> omega

theorem double17 (m : ℕ) (hm : 1 ≤ m) :
    (47 * m + 16) / 17 ≤ M m (2 * m) + 2 := by
  by_cases he : 8 * m + 2 < 5 * (2 * m)
  · have h := savings17 extra m (2 * m) hm (by omega) (by omega) he
    split_ifs at h <;> omega
  have := extra m (2 * m) hm (by omega) (by omega)
  split_ifs at this <;> omega

theorem double206 (m : ℕ) (hm : 1 ≤ m) :
    (583 * m + 205) / 206 ≤ M m (2 * m) + 6 := by
  have := savings206 extra m (2 * m) hm (by omega) (by omega) (by omega)
  omega

/-- At ratio two, the ceiling expression is the exact integral form of
the Appendix C bound on savings. -/
theorem double347 (m : ℕ) (hm : 1 ≤ m) :
    3 * m - 1 - M m (2 * m) ≤
      (8 * (7 * m - (if m < 16 then 5 else 11)) + 346) / 347 := by
  have h := extra m (2 * m) hm (by omega) (by omega)
  split_ifs at * <;> omega

/-- **Proposition 12** (`extra`), the outer ray. -/
theorem outer_ray (t : ℕ) (ht : 1 ≤ t) :
    105 * t - 1 ≤ M (36 * t) (77 * t) := by
  have h := extra (36 * t) (77 * t) (by omega) (by omega) (by omega)
  split_ifs at h <;> omega

theorem double_example : 2837 ≤ M 1000 2000 := by
  have h := double347 extra 1000 (by decide)
  norm_num at h
  omega

/-- At the excluded length pair of Section 6.1, the saving bound supplies
the matching lower bound for a tree of depth 22. -/
theorem nine_exact (h : CanMerge 9 15 22) : M 9 15 = 22 := by
  have hu := (M_optimum 9 15).2 _ h
  have hl := extra 9 15 (by decide) (by decide) (by decide)
  norm_num at hl
  omega

theorem seven_lower : 17 ≤ M 7 12 := by
  have hl := extra 7 12 (by decide) (by decide) (by decide)
  norm_num at hl
  omega

/-- Linear bound used to compare with the information-theoretic lower bound. -/
theorem counting_linear (m n : ℕ) (hm : 1 ≤ m) (hl : 8 * m ≤ 5 * n) (hu : n ≤ 2 * m) :
    33 * m + 7 * n ≤ 17 * (M m n + 2) := by
  have h := extra m n hm (by omega) (by omega)
  split_ifs at h <;> omega

open Filter Topology

/-- **Proposition 12** (`extra`), asymptotic rate on the ray of slope two. -/
theorem mu_two_lower : 985 / 347 ≤ mu 2 := by
  have ht : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ) / m) atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _
      (Nat.cast_pos.mpr hm : 0 < (m : ℝ)).ne']
  have hμ := tendsto_rate (m := id) (n := fun m => 2 * m) (by norm_num : (1 : ℝ) ≤ 2)
    tendsto_id ht
  have hb : Tendsto (fun m : ℕ => (985 : ℝ) / 347 - 2 / m) atTop (𝓝 (985 / 347)) := by
    simpa using (tendsto_const_nhds (x := (985 : ℝ) / 347)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  apply le_of_tendsto_of_tendsto hb hμ
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h := double347 extra m hm
  have h' : 985 * (m : ℝ) ≤ 347 * ((M m (2 * m) : ℝ) + 2) := by
    exact_mod_cast (show 985 * m ≤ 347 * (M m (2 * m) + 2) by split_ifs at h <;> omega)
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  dsimp
  rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith

end Savings

end TapeMerge
