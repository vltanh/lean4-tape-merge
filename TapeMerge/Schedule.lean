module

public import TapeMerge.Consequences
import Mathlib.Tactic.IntervalCases

/-!
# The final merge of the list sorting schedule

The counter rule of Linux `lib/list_sort.c` (revision `2687c848e578`,
lines 135 to 243) is modeled on run lengths in order from newest to oldest.
The state records sizes only. It does not model pointer manipulation, equal
keys or callbacks used to yield processor time.
-/

@[expose] public section

namespace TapeMerge.Schedule

def mergeNext (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => (x + y) :: ys

/-- Pass over one pending run for every trailing one in the count.
At the first clear bit, merge the next pair if higher bits remain. -/
def carry : ℕ → List ℕ → List ℕ
  | _, [] => []
  | c, x :: xs =>
    if c % 2 = 1 then x :: carry (c / 2) xs
    else if c = 0 then x :: xs
    else mergeNext x xs

/-- The input step performs the indicated merge before adding a singleton. -/
def pending : ℕ → List ℕ
  | 0 => []
  | n + 1 => 1 :: carry n (pending n)

/-- The indicated run pair exists and both sizes equal the current power of two.
Every skipped run has the size corresponding to its bit. -/
def legal : ℕ → ℕ → List ℕ → Prop
  | c, _, [] => c = 0
  | c, p, x :: xs =>
    if c % 2 = 1 then x = p ∧ legal (c / 2) (2 * p) xs
    else c = 0 ∨ (x = p ∧ ∃ ys, xs = p :: ys)

private theorem carry_double (c : ℕ) (xs : List ℕ) :
    carry c (xs.map (2 * ·)) = (carry c xs).map (2 * ·) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, carry, carry]
    split
    · rw [List.map_cons, ih]
    split
    · rfl
    cases xs <;> simp [mergeNext, Nat.mul_add]

private theorem legal_double (c p : ℕ) (xs : List ℕ) (h : legal c p xs) :
    legal c (2 * p) (xs.map (2 * ·)) := by
  induction xs generalizing c p with
  | nil => exact h
  | cons x xs ih =>
    rw [List.map_cons, legal]
    rw [legal] at h
    split at h
    · next he =>
      rw [ite_eq_left he, h.1]
      exact ⟨rfl, ih _ _ h.2⟩
    · next he =>
      rw [ite_eq_right he]
      rcases h with h | ⟨rfl, ys, rfl⟩
      · exact .inl h
      · exact .inr ⟨rfl, _, rfl⟩

/-- At odd lengths there is a single new singleton. Stripping it and
halving the older sizes gives the pending runs for the halved length. -/
theorem odd (k : ℕ) : pending (2 * k + 1) = 1 :: (pending k).map (2 * ·) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pending, pending, ih, carry.eq_2 (2*k+1),
      ite_eq_left (by omega), show (2 * k + 1) / 2 = k by omega, carry_double,
      carry, ite_eq_right (by omega), ite_eq_right (by omega), pending.eq_2 k]
    rfl

/-- The next insertion leaves two singletons and the scaled result of
the carry at the halved length. -/
theorem even (k : ℕ) :
    pending (2 * k + 2) = 1 :: 1 :: (carry k (pending k)).map (2 * ·) := by
  rw [pending, odd, carry, ite_eq_left (by omega), show (2 * k + 1) / 2 = k by omega,
    carry_double]

theorem legal_pending (n : ℕ) : legal n 1 (pending n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      exact rfl
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · let k := n / 2 - 1
      rw [show n = 2 * k + 2 by omega, even, legal, ite_eq_right (by omega)]
      exact .inr ⟨rfl, _, rfl⟩
    · let k := n / 2
      have hk := legal_double k 1 _ (ih k (by omega))
      rw [show n = 2 * k + 1 by omega, odd, legal, ite_eq_left (by omega),
        show (2 * k + 1) / 2 = k by omega]
      exact ⟨rfl, hk⟩

private theorem carry_sum (c : ℕ) (xs : List ℕ) : (carry c xs).sum = xs.sum := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [carry]
    split
    · rw [List.sum_cons, List.sum_cons, ih]
    split
    · rfl
    cases xs <;> simp [mergeNext, Nat.add_assoc]

theorem pending_sum (n : ℕ) : (pending n).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pending, List.sum_cons, carry_sum, ih, Nat.add_comm]

private theorem oldest_power (e N : ℕ) (hl : 3 * 2 ^ e ≤ N) (hu : N < 6 * 2 ^ e) :
    (pending N).getLast? = some (2 ^ (e + 1)) := by
  induction e generalizing N with
  | zero =>
    norm_num at hl hu
    interval_cases N <;> decide
  | succ e ih =>
    rw [Nat.pow_succ] at hl hu
    have hp : 0 < 2 ^ e := Nat.pow_pos (by decide)
    have h := ih (N / 2) (by omega) (by omega)
    rw [Nat.pow_succ, Nat.mul_comm _ 2]
    rcases Nat.mod_two_eq_zero_or_one N with he | ho
    · let k := N / 2 - 1
      rw [show N / 2 = k + 1 by omega, pending] at h
      have hh : (carry k (pending k)).getLast? = some (2 ^ (e + 1)) := by
        rw [List.getLast?_cons] at h
        cases hv : (carry k (pending k)).getLast? <;> rw [hv] at h
        · simp only [Option.getD_none, Option.some.injEq, Nat.pow_succ] at h
          omega
        · simpa using h
      rw [show N = 2 * k + 2 by omega, even, List.getLast?_cons_cons,
        List.getLast?_cons, List.getLast?_map, hh]
      rfl
    · let k := N / 2
      rw [show N = 2 * k + 1 by omega, odd, List.getLast?_cons, List.getLast?_map, h]
      rfl

/-- The oldest pending run has length p throughout its full counter interval. -/
theorem oldest {p N : ℕ} (pow : ∃ e : ℕ, p = 2 ^ e) (hp : 2 ≤ p)
    (hl : 3 * p / 2 ≤ N) (hu : N < 3 * p) : (pending N).getLast? = some p := by
  obtain ⟨e, rfl⟩ := pow
  cases e with
  | zero => simp at hp
  | succ e =>
    rw [Nat.pow_succ] at hl hu
    exact oldest_power e N (by omega) (by omega)

/-- Record the incoming run and the accumulated length at each step of the final fold. -/
def foldStep (sizes : ℕ × ℕ) (x : ℕ) : ℕ × ℕ := (x, sizes.1 + sizes.2)

def finalLengths (N : ℕ) : ℕ × ℕ := (pending N).foldl foldStep (0, 0)

private theorem fold_sum (xs : List ℕ) (s : ℕ × ℕ) :
    (xs.foldl foldStep s).1 + (xs.foldl foldStep s).2 = s.1 + s.2 + xs.sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.sum_cons]
    dsimp [foldStep]
    omega

theorem final_lengths {p N : ℕ} (pow : ∃ e : ℕ, p = 2 ^ e) (hp : 2 ≤ p)
    (hl : 3 * p / 2 ≤ N) (hu : N < 3 * p) : finalLengths N = (p, N - p) := by
  obtain ⟨xs, h⟩ := List.getLast?_eq_some_iff.mp (oldest pow hp hl hu)
  have hs := pending_sum N
  rw [h, List.sum_append, List.sum_singleton] at hs
  unfold finalLengths
  rw [h, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (p, (xs.foldl foldStep (0, 0)).1 + (xs.foldl foldStep (0, 0)).2) = _
  rw [fold_sum]
  dsimp
  congr 1
  omega

/-- The deterministic optimum for the last merge of the count-based schedule. -/
theorem optimal_final
    (endpt : ∀ m n : ℕ, 1 ≤ m → m ≤ n → n ≤ L19 m → Optimum m n (m + n - 1))
    {p N : ℕ} (pow : ∃ e : ℕ, p = 2 ^ e) (hp : 16 ≤ p)
    (hl : 2 * p ≤ N) (hu : N ≤ p + (31 * p + 8) / 19) :
    Optimum (finalLengths N).1 (finalLengths N).2 (N - 1) := by
  rw [final_lengths pow (by omega) (by omega) (by omega)]
  exact final_merge endpt p N hp hl hu

end TapeMerge.Schedule
