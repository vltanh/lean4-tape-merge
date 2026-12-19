module

public import TapeMerge.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Rank words and interleavings

The indices of both input lists start at one. Given sorted keys, a row rank
counts the initial segment of the other list lying strictly below that key.
Conversely, a valid rank word determines positions for every key in an
interleaving, with precisely the same cross-list comparisons.
-/

@[expose] public section

namespace TapeMerge

/-- Strict increase on the active indices of a list. -/
def Increasing {α : Type*} [LinearOrder α] (m : ℕ) (A : ℕ → α) : Prop :=
  ∀ i j, 1 ≤ i → i < j → j ≤ m → A i < A j

/-- The length of the initial segment of the sorted list B below x. -/
def below {α : Type*} [LinearOrder α] (n : ℕ) (B : ℕ → α) (x : α) : ℕ :=
  Nat.findGreatest (fun j => 1 ≤ j → B j < x) n

theorem below_le {α : Type*} [LinearOrder α] (n : ℕ) (B : ℕ → α) (x : α) :
    below n B x ≤ n := Nat.findGreatest_le _

private theorem below_spec {α : Type*} [LinearOrder α] (n : ℕ) (B : ℕ → α) (x : α)
    (h : 1 ≤ below n B x) : B (below n B x) < x :=
  Nat.findGreatest_spec (P := fun j => 1 ≤ j → B j < x) (Nat.zero_le n)
    (fun he => by omega) h

theorem below_mono {α : Type*} [LinearOrder α] (n : ℕ) (B : ℕ → α) {x y : α}
    (h : x ≤ y) : below n B x ≤ below n B y :=
  Nat.le_findGreatest (P := fun j => 1 ≤ j → B j < y) (below_le _ _ _)
    (fun h' => (below_spec n B x h').trans_le h)

/-- On a sorted list, the rank query is exactly the comparison with B at index j. -/
theorem below_iff {α : Type*} [LinearOrder α] {n j : ℕ} {B : ℕ → α} {x : α}
    (hB : ∀ u v, 1 ≤ u → u ≤ v → v ≤ n → B u ≤ B v)
    (hj : 1 ≤ j) (hjn : j ≤ n) : j ≤ below n B x ↔ B j < x := by
  constructor
  · intro he
    exact (hB _ _ hj he (below_le _ _ _)).trans_lt (below_spec n B x (hj.trans he))
  · intro he
    exact Nat.le_findGreatest (P := fun j => 1 ≤ j → B j < x) hjn (fun _ => he)

theorem Increasing.mono {α : Type*} [LinearOrder α] {m : ℕ} {A : ℕ → α}
    (h : Increasing m A) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) :
    A i ≤ A j := by
  rcases hij.eq_or_lt with rfl | h'
  · exact le_rfl
  exact (h _ _ hi h' hj).le

/-- Sorted input keys give a valid rank word. -/
theorem valid_ranks {α : Type*} [LinearOrder α] {m n : ℕ} {A : ℕ → α}
    (B : ℕ → α) (hA : Increasing m A) : Valid m n (fun i => below n B (A i)) :=
  ⟨fun _ _ _ => below_le _ _ _, fun _ _ hi hij hj => below_mono n B (hA.mono _ _ hi hij hj)⟩

/-- A key's position is its own index plus the number of preceding keys of the other list. -/
def posA (w : Word) (i : ℕ) := i + w i

def posB (m : ℕ) (w : Word) (j : ℕ) := j + below m w j

theorem Valid.increasingA {m n : ℕ} {w : Word} (h : Valid m n w) :
    Increasing m (posA w) := by
  intro i j hi hij hj
  exact Nat.add_lt_add_of_lt_of_le hij (h.2 i j hi hij.le hj)

theorem increasingB (m n : ℕ) (w : Word) : Increasing n (posB m w) := by
  intro i j _ hij _
  exact Nat.add_lt_add_of_lt_of_le hij (below_mono m w hij.le)

/-- A comparison at an active row selects the corresponding strict order of positions. -/
theorem Valid.positions {m n : ℕ} {w : Word} (h : Valid m n w) (i j : ℕ)
    (hi : 1 ≤ i) (him : i ≤ m) :
    (j ≤ w i ∧ posB m w j < posA w i) ∨ (w i < j ∧ posA w i < posB m w j) := by
  have h' := below_iff (x := j) h.2 hi him
  unfold posA posB
  omega

theorem Valid.rank_eq {m n : ℕ} {w : Word} (h : Valid m n w) (i : ℕ)
    (hi : 1 ≤ i) (him : i ≤ m) : below n (posB m w) (posA w i) = w i := by
  have hq (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      j ≤ below n (posB m w) (posA w i) ↔ j ≤ w i := by
    rw [below_iff (increasingB m n w).mono hj hjn]
    have := h.positions i j hi him
    omega
  have hn := below_le n (posB m w) (posA w i)
  have hw := h.1 i hi him
  apply Nat.le_antisymm
  · by_cases h' : 1 ≤ below n (posB m w) (posA w i)
    · exact (hq _ h' hn).mp le_rfl
    omega
  · by_cases h' : 1 ≤ w i
    · exact (hq _ h' hw).mpr le_rfl
    omega

open Finset

private theorem card_positions {m : ℕ} {A : Word} (h : Increasing m A) :
    ((Finset.Icc 1 m).image A).card = m := by
  rw [Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  intro i hi j hj he
  obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj, hj'⟩ := Finset.mem_Icc.mp hj
  rcases lt_trichotomy i j with hlt | hEq | hgt
  · exact ((h i j hi hlt hj').ne he).elim
  · exact hEq
  · exact ((h j i hj hgt hi').ne he.symm).elim

/-- The two lists of positions fill the output interval. -/
theorem Valid.cover {m n : ℕ} {w : Word} (h : Valid m n w) :
    (Finset.Icc 1 m).image (posA w) ∪ (Finset.Icc 1 n).image (posB m w) =
      Finset.Icc 1 (m + n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    rcases Finset.mem_union.mp hk with ha | hb
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨hi.trans (Nat.le_add_right _ _),
        Nat.add_le_add hi' (h.1 _ hi hi')⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hj, hj'⟩ := Finset.mem_Icc.mp hj
      have := below_le m w j
      unfold posB
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_union_of_disjoint, card_positions h.increasingA,
    card_positions (increasingB m n w), Nat.card_Icc]
  · omega
  rw [Finset.disjoint_left]
  intro k ha hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp hb
  obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hi
  have := h.positions i j hi hi'
  omega

/-- Every valid rank word is realized by sorted lists of distinct integer keys. -/
theorem valid_iff_realizable {m n : ℕ} {w : Word} :
    Valid m n w ↔ ∃ A B : Word, Increasing m A ∧ Increasing n B ∧
      (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → A i ≠ B j) ∧
      ∀ i, 1 ≤ i → i ≤ m → below n B (A i) = w i := by
  constructor
  · intro h
    refine ⟨posA w, posB m w, h.increasingA, increasingB _ _ _, ?_, h.rank_eq⟩
    intro i j hi hi' _ _
    have := h.positions i j hi hi'
    omega
  · rintro ⟨A, B, hA, _, _, he⟩
    have hv := valid_ranks (n := n) B hA
    constructor
    · intro i hi hi'
      rw [← he _ hi hi']
      exact hv.1 i hi hi'
    · intro i j hi hij hj
      rw [← he i hi (hij.trans hj), ← he j (hi.trans hij) hj]
      exact hv.2 i j hi hij hj

end TapeMerge
