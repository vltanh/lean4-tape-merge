module

public import TapeMerge.Consequences
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Counting merges

A choice of the A positions in the output determines a valid vector of ranks.
A tree with budget k can distinguish at most 2^k such choices. The binomial
estimate measures the distance of this bound from the comparison lower bound.
-/

public section

namespace TapeMerge

open Finset

private theorem tree_count {m n : ℕ} {α : Type*} (w : α → Word)
    (inj : ∀ x y, (∀ i, 1 ≤ i → i ≤ m → w x i = w y i) → x = y)
    (t : Tree) (k : ℕ) (P : Word → Prop) (s : Finset α)
    (ht : Solves m n P t) (hp : ∀ x ∈ s, P (w x)) (hc : ∀ x ∈ s, cost (w x) t ≤ k) :
    s.card ≤ 2 ^ k := by
  induction t generalizing k P s with
  | leaf =>
    rw [Solves] at ht
    refine le_trans (b := 1) (Finset.card_le_one.mpr ?_) (Nat.pow_pos (by decide))
    exact fun x hx y hy => inj x y (ht _ _ (hp x hx) (hp y hy))
  | ask i j l r ihl ihr =>
    rw [Solves] at ht
    cases k with
    | zero =>
      by_cases h : s.Nonempty
      · obtain ⟨x, hx⟩ := h
        have := hc x hx
        rw [cost] at this
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    | succ k =>
      let test := fun x => j ≤ w x i
      have hl : (s.filter test).card ≤ 2 ^ k := by
        refine ihl k _ _ ht.2.2.2.2.1 ?_ ?_
        · intro x hx
          obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
          exact ⟨hp x h, he⟩
        · intro x hx
          obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
          have := hc x h
          rw [cost, ite_eq_left he] at this
          omega
      have hr : (s.filter (fun x => ¬ test x)).card ≤ 2 ^ k := by
        refine ihr k _ _ ht.2.2.2.2.2 ?_ ?_
        · intro x hx
          obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
          exact ⟨hp x h, Nat.lt_of_not_ge he⟩
        · intro x hx
          obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
          have := hc x h
          rw [cost, ite_eq_right he] at this
          omega
      rw [← Finset.card_filter_add_card_filter_not test, Nat.pow_succ]
      omega

private theorem spacing {m : ℕ} (f : Fin m ↪o ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    f ⟨i, by omega⟩ + j ≤ f ⟨j, hj⟩ + i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := ih (by omega)
    have h' : f ⟨j, by omega⟩ < f ⟨j + 1, hj⟩ := f.strictMono (by simp)
    omega

/-- The position of A at index i, minus its predecessors from its own list. -/
private def ranks {m : ℕ} (f : Fin m ↪o ℕ) : Word :=
  fun i => if h : i - 1 < m then f ⟨i - 1, h⟩ - (i - 1) else 0

private theorem ranks_valid {m n : ℕ} (f : Fin m ↪o ℕ)
    (hn : ∀ i, f i < m + n) : Valid m n (ranks f) := by
  constructor
  · intro i hi him
    have h := spacing f (show i - 1 ≤ m - 1 by omega) (by omega)
    have h' := hn ⟨m - 1, by omega⟩
    rw [ranks, dite_eq_left (by omega)]
    omega
  · intro i j hi hij hj
    have h := spacing f (show i - 1 ≤ j - 1 by omega) (by omega)
    unfold ranks
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    omega

private theorem ranks_inj {m : ℕ} (f g : Fin m ↪o ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ m → ranks f i = ranks g i) : f = g := by
  ext i
  have hi := h (i.val + 1) (by omega) i.isLt
  simp only [ranks, Nat.add_sub_cancel, dite_eq_left i.isLt, Fin.eta] at hi
  have hf := spacing f (Nat.zero_le i.val) i.isLt
  have hg := spacing g (Nat.zero_le i.val) i.isLt
  simp only [Fin.eta] at hf hg
  omega

/-- Every possible choice of the A positions needs a distinct leaf. -/
theorem binomial_le_pow (m n : ℕ) : (m + n).choose m ≤ 2 ^ M m n := by
  let s := (Finset.range (m + n)).powersetCard m
  let f := fun x : s => x.val.orderEmbOfFin (Finset.mem_powersetCard.mp x.property).2
  obtain ⟨t, ht, hc⟩ := (M_optimum m n).1
  have hv (x : s) : Valid m n (ranks (f x)) := by
    refine ranks_valid (f x) ?_
    intro i
    exact Finset.mem_range.mp ((Finset.mem_powersetCard.mp x.property).1
      (Finset.orderEmbOfFin_mem _ _ i))
  have hi (x y : s)
      (h : ∀ i, 1 ≤ i → i ≤ m → ranks (f x) i = ranks (f y) i) : x = y := by
    have hr : Set.range (f x) = Set.range (f y) := by rw [ranks_inj (f x) (f y) h]
    simp only [f, Finset.range_orderEmbOfFin, Finset.coe_inj] at hr
    exact Subtype.ext hr
  have h := tree_count (fun x : s => ranks (f x)) hi t _ _ s.attach ht
    (fun x _ => hv x) (fun x _ => hc _ (hv x))
  simpa only [s, Finset.card_attach, Finset.card_powersetCard, Finset.card_range] using h

/-- The information-theoretic lower bound with the logarithm rounded up. -/
theorem counting_lower (m n : ℕ) : Nat.clog 2 ((m + n).choose m) ≤ M m n :=
  Nat.clog_le_of_le_pow (binomial_le_pow m n)

/-- The term selecting m occurrences of 1 from (1 + 2)^(m+n) is at most the full sum. -/
theorem binomial_upper (m n : ℕ) :
    ((m + n).choose m : ℝ) ≤ 3 ^ m * (3 / 2) ^ n := by
  have h : 2 ^ n * ((m + n).choose m : ℝ) ≤ 3 ^ (m + n) := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, add_pow]
    have hs := Finset.single_le_sum
      (s := Finset.range (m + n + 1))
      (f := fun i => (1 : ℝ)^i * 2^(m+n-i) * (m+n).choose i)
      (fun i _ => by positivity) (show m ∈ Finset.range (m+n+1) by simp)
    simpa using hs
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, ← pow_add]
  exact h

private theorem log_two : Real.logb 2 2 = 1 := by
  rw [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- The coefficient of the linear gap is positive. -/
theorem counting_gap_pos : 0 < 47 / 17 - Real.logb 2 (27 / 4) := by
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < (27 / 4) ^ 17)
    (by norm_num : (27 / 4 : ℝ) ^ 17 < 2 ^ 47)
  rw [Real.logb_pow, Real.logb_pow, log_two] at h
  norm_num at h
  linarith

/-- On the interval from 8/5 to 2, the savings estimate leaves a linear gap
above the logarithm of the number of merges. -/
theorem counting_gap
    (extra : ∀ m n : ℕ, 1 ≤ m → m ≤ n → 36 * n ≤ 77 * m →
      m + n - 1 - M m n ≤ (8 * (19 * n - (31 * m + (if m < 16 then 5 else 11))) + 346) / 347)
    (m n : ℕ) (hm : 1 ≤ m) (hl : 8 * m ≤ 5 * n) (hu : n ≤ 2 * m) :
    (47 / 17 - Real.logb 2 (27 / 4)) * m - 2 ≤
      (M m n : ℝ) - Real.logb 2 ((m + n).choose m) := by
  have h₁ : 33 * (m : ℝ) + 7 * (n : ℝ) ≤ 17 * ((M m n : ℝ) + 2) := by
    exact_mod_cast counting_linear extra m n hm hl hu
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (binomial_upper m n)
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at h₂
  have h₃ : 7 / 17 < Real.logb 2 (3 / 2) := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2 ^ 7)
      (by norm_num : (2 : ℝ) ^ 7 < (3 / 2) ^ 17)
    rw [Real.logb_pow, Real.logb_pow, log_two] at h
    norm_num at h
    linarith
  have h₄ : (n : ℝ) ≤ 2 * m := by exact_mod_cast hu
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr h₃.le)
  rw [show (27 : ℝ) / 4 = 3 * (3 / 2) ^ 2 by norm_num, Real.logb_mul (by norm_num)
    (by norm_num), Real.logb_pow, Nat.cast_ofNat]
  linarith

end TapeMerge
