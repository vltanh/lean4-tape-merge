module

public import TapeMerge.Defs
import Mathlib.Data.Finset.Card

/-!
# Head comparisons and alternating merges

The head comparison consumes one of the remaining keys. On an alternating input,
swapping any adjacent pair changes just one comparison outcome. These comparisons
have distinct sums of ranks, so each needs a separate node on the input's path.
-/

public section

namespace TapeMerge

/-- With a keys of A and b keys of B emitted, the first a ranks are known
and all remaining ranks are at least b. The parameter k bounds the remaining length. -/
private theorem tapeAux (m n k a b : ℕ) (P : Word → Prop)
    (hk : m + n ≤ a + b + k)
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
    by_cases hb : n ≤ b
    · refine ⟨.leaf, ?_, fun w _ => by simp [cost]⟩
      rw [Solves]
      intro u v hu hv' i hi him
      by_cases hia : i ≤ a
      · exact he u v hu hv' i hi hia
      have := hl u hu i (by omega) him
      have := hl v hv' i (by omega) him
      have := (hv u hu).1 i hi him
      have := (hv v hv').1 i hi him
      omega
    have hk' : 2 ≤ k := by omega
    obtain ⟨l, sl, cl⟩ := ih (k - 1) (by omega) a (b + 1)
      (fun w => P w ∧ b + 1 ≤ w (a + 1)) (by omega)
      (fun w hw => hv w hw.1) (fun u v hu hv => he u v hu.1 hv.1)
      (fun w hw i hi him => hw.2.trans ((hv w hw.1).2 (a + 1) i (by omega) hi him))
    obtain ⟨r, sr, cr⟩ := ih (k - 1) (by omega) (a + 1) b
      (fun w => P w ∧ w (a + 1) < b + 1) (by omega)
      (fun w hw => hv w hw.1) (by
        intro u v hu hv' i hi hia
        by_cases h : i ≤ a
        · exact he u v hu.1 hv'.1 i hi h
        have := hl u hu.1 (a + 1) (by omega) (by omega)
        have := hl v hv'.1 (a + 1) (by omega) (by omega)
        have h' : i = a + 1 := by omega
        rw [h']
        omega)
      (fun w hw i hi => hl w hw.1 i (by omega))
    refine ⟨.ask (a + 1) (b + 1) l r, ?_, ?_⟩
    · rw [Solves]
      exact ⟨by omega, by omega, by omega, by omega, sl, sr⟩
    · intro w hw
      rw [cost]
      split
      · next h => have := cl w ⟨hw, h⟩; omega
      · next h => have := cr w ⟨hw, Nat.lt_of_not_ge h⟩; omega

/-- Comparing the current heads uses at most m + n − 1 comparisons. -/
theorem tapeUpper (m n : ℕ) : CanMerge m n (m + n - 1) :=
  tapeAux m n (m + n) 0 0 (Valid m n) (by omega) (fun _ h => h)
    (fun _ _ _ _ _ hi hi' => by omega) (fun _ _ _ _ _ => Nat.zero_le _)

/-- The diagonal indices of queries encountered on one path. -/
private def diagonals (w : Word) : Tree → Finset ℕ
  | .leaf => ∅
  | .ask i j l r =>
      insert (i + j - 2) (if j ≤ w i then diagonals w l else diagonals w r)

private theorem card_diagonals (w : Word) (t : Tree) :
    (diagonals w t).card ≤ cost w t := by
  induction t with
  | leaf => simp [diagonals, cost]
  | ask i j l r ihl ihr =>
    rw [diagonals, cost]
    refine (Finset.card_insert_le _ _).trans ?_
    split
    · exact Nat.add_le_add_right ihl 1
    · exact Nat.add_le_add_right ihr 1

/-- If two possible inputs differ and every comparison outside diagonal k agrees,
a solving tree must test that diagonal on the path of the first input. -/
private theorem detects {m n : ℕ} {P : Word → Prop} {w v : Word} {i k : ℕ}
    (hi : 1 ≤ i) (him : i ≤ m) (hne : w i ≠ v i)
    (hsame : ∀ a b, k ≠ a + b - 2 → (b ≤ w a ↔ b ≤ v a))
    (hw : P w) (hv : P v) (t : Tree) (hs : Solves m n P t) :
    k ∈ diagonals w t := by
  induction t generalizing P with
  | leaf =>
    rw [Solves] at hs
    exact (hne (hs w v hw hv i hi him)).elim
  | ask a b l r ihl ihr =>
    rw [Solves] at hs
    rw [diagonals, Finset.mem_insert]
    by_cases h : k = a + b - 2
    · exact .inl h
    right
    have he := hsame a b h
    split
    · next hy => exact ihl ⟨hw, hy⟩ ⟨hv, he.mp hy⟩ hs.2.2.2.2.1
    · next hn => exact ihr ⟨hw, by omega⟩ ⟨hv, by omega⟩ hs.2.2.2.2.2

/-- An alternating word has rank i − d. The choice d = 0 starts with B,
and d = 1 starts with A. Public restrictions may be used if they admit
all valid words within one rank of this word at each position. -/
theorem alternatingScore {m n : ℕ} {P D : Word → Prop} (d : ℕ)
    (hd : d ≤ 1) (hm : m ≤ n + d) (hn : n + d ≤ m + 1)
    (hp : ∀ w, Valid m n w →
      (∀ i, 1 ≤ i → i ≤ m → i ≤ w i + d + 1 ∧ w i + d ≤ i + 1) → P w)
    (hD : D (fun i => i - d)) : Score m n P D (m + n - 1) := by
  intro t hs
  let w : Word := fun i => i - d
  have hw : P w := hp w ⟨fun _ _ _ => by dsimp [w]; omega,
    fun _ _ _ _ _ => by dsimp [w]; omega⟩ (fun _ _ _ => by dsimp [w]; omega)
  refine ⟨w, hw, hD, ?_⟩
  suffices h : Finset.range (m + n - 1) ⊆ diagonals w t by
    have hc := (Finset.card_le_card h).trans (card_diagonals w t)
    rwa [Finset.card_range] at hc
  intro k hk
  rw [Finset.mem_range] at hk
  let i := (k + d) / 2 + 1
  let j := k + 2 - i
  have hi : 1 ≤ i := by omega
  have him : i ≤ m := by omega
  have hj : 1 ≤ j := by omega
  have hjn : j ≤ n := by omega
  have he : k = i + j - 2 := by omega
  have hadj : j = w i ∨ j = w i + 1 := by dsimp [w]; omega
  let v : Word := fun a => if a = i then (if j ≤ w i then j - 1 else j) else w a
  have hv : P v := by
    apply hp
    · constructor
      · intro a ha ham
        dsimp [v, w] at *
        split_ifs <;> omega
      · intro a b ha hab hbm
        dsimp [v, w] at *
        split_ifs <;> omega
    · intro a ha ham
      dsimp [v, w] at *
      split_ifs <;> omega
  apply detects hi him _ _ hw hv t hs
  · simp only [v, ite_true]
    split <;> omega
  · intro a b hk'
    dsimp [v, w] at *
    split_ifs <;> omega

/-- Alternation forces the full comparison count for equal lengths and
when the second list has one extra key. -/
theorem alternating (m n : ℕ) (_hm : 1 ≤ m) (hn : m ≤ n) (h : n ≤ m + 1) :
    Optimum m n (m + n - 1) := by
  refine ⟨tapeUpper m n, ?_⟩
  rintro b ⟨t, hs, hc⟩
  obtain ⟨w, hw, _, hk⟩ := alternatingScore (P := Valid m n) (D := fun _ => True)
    0 (by omega) (by omega) (by omega) (fun _ hv _ => hv) trivial t hs
  exact hk.trans (hc w hw)

end TapeMerge
