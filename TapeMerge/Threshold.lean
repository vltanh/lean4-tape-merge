module

public import TapeMerge.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# The last optimal length

Binary search locates a rank within a known interval. Independent searches give
an insertion bound. Looking ahead by a pair of keys gives a linear bound that
places every last optimal length at or below twice the shorter length.
-/

public section

namespace TapeMerge

/-- Locate the rank at i by halving a range of at most 2^k slots, then run
the given continuation once that rank is known. -/
private theorem locate {m n i r : ℕ} (hi : 1 ≤ i) (him : i ≤ m)
    (k lo hi' : ℕ) (P : Word → Prop) (hslots : hi' < lo + 2 ^ k)
    (hbound : hi' ≤ n) (hP : ∀ w, P w → lo ≤ w i ∧ w i ≤ hi')
    (finish : ∀ Q : Word → Prop, (∀ w, Q w → P w) → (∀ u v, Q u → Q v → u i = v i) →
      ∃ t, Solves m n Q t ∧ ∀ w, Q w → cost w t ≤ r) :
    ∃ t, Solves m n P t ∧ ∀ w, P w → cost w t ≤ r + k := by
  induction k generalizing lo hi' P with
  | zero =>
    rw [Nat.pow_zero] at hslots
    exact finish P (fun _ h => h) fun u v hu hv => by
      have := hP u hu
      have := hP v hv
      omega
  | succ k ih =>
    rw [Nat.pow_succ] at hslots
    let j := lo + 2 ^ k
    have hj : 0 < j := by
      have : 0 < 2 ^ k := Nat.pow_pos (by decide)
      omega
    by_cases h : hi' < j
    · obtain ⟨t, ht, hc⟩ := ih lo hi' P h hbound hP finish
      exact ⟨t, ht, fun w hw => (hc w hw).trans (by omega)⟩
    obtain ⟨l, hl, cl⟩ := ih j hi' (fun w => P w ∧ j ≤ w i) (by omega)
      hbound (fun w hw => ⟨hw.2, (hP w hw.1).2⟩)
      (fun Q hQ => finish Q (fun w hw => (hQ w hw).1))
    obtain ⟨t, ht, ct⟩ := ih lo (j - 1) (fun w => P w ∧ w i < j) (by omega)
      (by omega) (fun w hw => ⟨(hP w hw.1).1, by omega⟩)
      (fun Q hQ => finish Q (fun w hw => (hQ w hw).1))
    refine ⟨.ask i j l t, ?_, ?_⟩
    · rw [Solves]
      exact ⟨hi, him, hj, by omega, hl, ht⟩
    · intro w hw
      rw [cost]
      split
      · next hy => exact Nat.succ_le_succ (cl w ⟨hw, hy⟩)
      · next hn => exact Nat.succ_le_succ (ct w ⟨hw, Nat.lt_of_not_ge hn⟩)

/-- Locate each of the remaining A keys independently in the full B list. -/
private theorem insertAux {m n k : ℕ} (hslots : n + 1 ≤ 2 ^ k)
    (r a : ℕ) (P : Word → Prop) (hr : a + r = m)
    (hv : ∀ w, P w → Valid m n w)
    (he : ∀ u v, P u → P v → ∀ i, 1 ≤ i → i ≤ a → u i = v i) :
    ∃ t, Solves m n P t ∧ ∀ w, P w → cost w t ≤ r * k := by
  induction r generalizing a P with
  | zero =>
    refine ⟨.leaf, ?_, fun w _ => by simp [cost]⟩
    rw [Solves]
    exact fun u v hu hv i hi him => he u v hu hv i hi (by omega)
  | succ r ih =>
    rw [Nat.succ_mul]
    refine locate (i := a + 1) (by omega) (by omega) k 0 n P (by omega) le_rfl
      (fun w hw => ⟨Nat.zero_le _, (hv w hw).1 _ (by omega) (by omega)⟩) ?_
    intro Q hQ hEq
    refine ih (a + 1) Q (by omega) (fun w hw => hv w (hQ w hw)) ?_
    intro u v hu hv' i hi hia
    by_cases h : i ≤ a
    · exact he u v (hQ u hu) (hQ v hv') i hi h
    rw [show i = a + 1 by omega]
    exact hEq u v hu hv'

/-- Binary insertion among n keys costs at most ⌈log₂(n + 1)⌉ comparisons per key. -/
theorem binaryInsertion (m n : ℕ) : CanMerge m n (m * Nat.clog 2 (n + 1)) :=
  insertAux (Nat.le_pow_clog (by decide : 1 < 2) (n + 1)) m 0 (Valid m n)
    (by omega) (fun _ h => h) (fun _ _ _ _ i hi hi' => by omega)

/-- After a and b keys have been emitted, compare the next A with the last B
in a block. Either consume the block, or find the rank of A within the block. -/
private theorem blockAux (m n r k a b : ℕ) (P : Word → Prop)
    (hk : (m - a) * (r + 1) + (n - b) / 2 ^ r ≤ k)
    (hv : ∀ w, P w → Valid m n w)
    (he : ∀ u v, P u → P v → ∀ i, 1 ≤ i → i ≤ a → u i = v i)
    (hl : ∀ w, P w → ∀ i, a < i → i ≤ m → b ≤ w i) :
    ∃ t, Solves m n P t ∧ ∀ w, P w → cost w t ≤ k - 1 := by
  induction k using Nat.strong_induction_on generalizing a b P with
  | ind k ih =>
    by_cases ha : m ≤ a
    · refine ⟨.leaf, ?_, fun w _ => by simp [cost]⟩
      rw [Solves]
      exact fun u v hu hv i hi him => he u v hu hv i hi (him.trans ha)
    let q := 2 ^ r
    have hq0 : 0 < q := Nat.pow_pos (by decide)
    have hdiv := Nat.zero_le ((n - b) / 2 ^ r)
    have hA : (m - a) * (r + 1) = (m - (a + 1)) * (r + 1) + (r + 1) := by
      rw [← Nat.succ_mul, show (m - (a + 1)).succ = m - a by omega]
    have short (Q : Word → Prop) (hQ : ∀ w, Q w → P w)
        (hq : ∀ w, Q w → w (a + 1) < b + q) :
        ∃ t, Solves m n Q t ∧ ∀ w, Q w → cost w t ≤ k - (r + 1) - 1 + r := by
      refine locate (i := a + 1) (by omega) (by omega) r b (min n (b + q - 1)) Q
        (by omega) (by omega) ?_ ?_
      · intro w hw
        have := hq w hw
        have := (hv w (hQ w hw)).1 (a + 1) (by omega) (by omega)
        exact ⟨hl w (hQ w hw) _ (by omega) (by omega), by omega⟩
      · intro R hR hEq
        refine ih (k - (r + 1)) (by omega) (a + 1) b R (by omega)
          (fun w hw => hv w (hQ w (hR w hw))) ?_
          (fun w hw i hi => hl w (hQ w (hR w hw)) i (by omega))
        intro u v hu hv' i hi hia
        by_cases h : i ≤ a
        · exact he u v (hQ u (hR u hu)) (hQ v (hR v hv')) i hi h
        rw [show i = a + 1 by omega]
        exact hEq u v hu hv'
    by_cases hb : b + q ≤ n
    · have hB : (n - b) / 2 ^ r = (n - (b + q)) / 2 ^ r + 1 := by
        rw [← Nat.add_div_right _ hq0, show n - (b + q) + q = n - b by omega]
      have hdiv' := Nat.zero_le ((n - (b + q)) / 2 ^ r)
      rw [hB] at hk
      obtain ⟨l, sl, cl⟩ := ih (k - 1) (by omega) a (b + q)
        (fun w => P w ∧ b + q ≤ w (a + 1)) (by omega)
        (fun w hw => hv w hw.1) (fun u v hu hv => he u v hu.1 hv.1)
        (fun w hw i hi him => hw.2.trans ((hv w hw.1).2 (a + 1) i (by omega) hi him))
      obtain ⟨t, st, ct⟩ := short (fun w => P w ∧ w (a + 1) < b + q)
        (fun _ hw => hw.1) (fun _ hw => hw.2)
      refine ⟨.ask (a + 1) (b + q) l t, ?_, ?_⟩
      · rw [Solves]
        exact ⟨by omega, by omega, by omega, hb, sl, st⟩
      · intro w hw
        rw [cost]
        split
        · next hy => have := cl w ⟨hw, hy⟩; omega
        · next hn => have := ct w ⟨hw, Nat.lt_of_not_ge hn⟩; omega
    · obtain ⟨t, st, ct⟩ := short P (fun _ hw => hw)
        (fun w hw => ((hv w hw).1 _ (by omega) (by omega)).trans_lt (by omega))
      exact ⟨t, st, fun w hw => (ct w hw).trans (by omega)⟩

/-- Hwang and Lin's binary merge bound for any block length 2^r. -/
theorem blockMerge (m n r : ℕ) : CanMerge m n (m * (r + 1) + n / 2 ^ r - 1) :=
  blockAux m n r (m * (r + 1) + n / 2 ^ r) 0 0 (Valid m n) (by simp)
    (fun _ h => h) (fun _ _ _ _ _ hi hi' => by omega) (fun _ _ _ _ _ => Nat.zero_le _)

/-- Binary merge with blocks of length two. -/
theorem binaryMerge (m n : ℕ) : CanMerge m n (2 * m + n / 2 - 1) := by
  simpa [Nat.mul_comm m 2] using blockMerge m n 1

/-- Tape optimality implies an upper bound on the ratio of the lengths. -/
theorem optimum_le_double {m n : ℕ} (hm : 1 ≤ m) (h : Optimum m n (m + n - 1)) :
    n ≤ 2 * m := by
  have := h.2 _ (binaryMerge m n)
  omega

/-- The diagonal belongs to the equality set and binary merge bounds that set above. -/
theorem existsAlpha (m : ℕ) (hm : 1 ≤ m) : ∃ a, Alpha m a := by
  classical
  let P := fun n => m ≤ n ∧ Optimum m n (m + n - 1)
  have hd : P m := ⟨le_rfl, alternating m m hm le_rfl (by omega)⟩
  have h : P (Nat.findGreatest P (2 * m)) := Nat.findGreatest_spec (by omega) hd
  exact ⟨_, h.1, h.2, fun n hmn ho => Nat.le_findGreatest (optimum_le_double hm ho) ⟨hmn, ho⟩⟩

/-- The largest optimal length is unique even if there are gaps in the equality set. -/
theorem Alpha.unique {m a b : ℕ} (ha : Alpha m a) (hb : Alpha m b) : a = b :=
  Nat.le_antisymm (hb.2.2 a ha.1 ha.2.1) (ha.2.2 b hb.1 hb.2.1)

open Filter Topology

private theorem alpha_upper (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ m → Alpha m (a m)) :
    ∀ᶠ m in atTop, (a m : ℝ) / m ≤ 2 := by
  refine (eventually_ge_atTop 1).mono ?_
  intro m hm
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm : 0 < (m : ℝ))]
  exact_mod_cast optimum_le_double hm (ha m hm).2.1

/-- Binary merge gives an asymptotic upper bound for the last optimal length. -/
theorem limsupAlpha (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ m → Alpha m (a m)) :
    limsup (fun m => (a m : ℝ) / m) atTop ≤ 2 := by
  have he : ∀ᶠ m in atTop, 0 ≤ (a m : ℝ) / m :=
    Eventually.of_forall fun m => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact limsup_le_of_le (isBoundedUnder_of_eventually_ge he).isCoboundedUnder_le
    (alpha_upper a ha)

/-- The determinant of the consecutive slopes is one, and 13/8 exceeds the golden ratio. -/
theorem ratio_chain : (1 + Real.sqrt 5) / 2 < 13 / 8 ∧ (13 : ℝ) / 8 < 31 / 19 := by
  have h : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by norm_num⟩

/-- Corollary 2. The affine optimality region gives a lower limit for the
last optimal length, without any assumption of monotonicity of the savings. -/
theorem liminfAlpha
    (h : ∀ m n : ℕ, 1 ≤ m → m ≤ n → 19 * n ≤ 31 * m + 5 → Optimum m n (m + n - 1))
    (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ m → Alpha m (a m)) :
    (31 : ℝ) / 19 ≤ liminf (fun m => (a m : ℝ) / m) atTop := by
  have ht : Tendsto (fun m : ℕ => (31 : ℝ) / 19 - 1 / m) atTop (𝓝 (31 / 19)) := by
    simpa using (tendsto_const_nhds (x := (31 : ℝ) / 19)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have he : ∀ᶠ m : ℕ in atTop, (31 : ℝ) / 19 - 1 / (m : ℝ) ≤ (a m : ℝ) / m := by
    refine (eventually_ge_atTop 1).mono ?_
    intro m hm
    have hn : m ≤ 31 * m / 19 := by omega
    have h₁ := (ha m hm).2.2 _ hn (h m _ hm hn (by omega))
    have h₂ : 31 * (m : ℝ) ≤ 19 * (a m : ℝ) + 18 := by
      exact_mod_cast (show 31 * m ≤ 19 * a m + 18 by omega)
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  exact ht.liminf_eq.ge.trans <| liminf_le_liminf he ht.isBoundedUnder_ge
    (isBoundedUnder_of_eventually_le (alpha_upper a ha)).isCoboundedUnder_ge

/-- The deterministic threshold cannot have the conjectured golden-ratio asymptotic
if the affine optimality bound holds. -/
theorem not_tendsto_golden
    (h : ∀ m n : ℕ, 1 ≤ m → m ≤ n → 19 * n ≤ 31 * m + 5 → Optimum m n (m + n - 1))
    (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ m → Alpha m (a m)) :
    ¬ Tendsto (fun m => (a m : ℝ) / m) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  intro ht
  exact (ratio_chain.1.trans ratio_chain.2).not_ge ((liminfAlpha h a ha).trans_eq ht.liminf_eq)

end TapeMerge
