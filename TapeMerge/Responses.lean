module

public import TapeMerge.Split

/-!
# Query responses and reversal

A forced comparison can be skipped without changing the public problem.
At a fresh query the adversary chooses an answer and counts the query
toward the target. Reversing both sorted lists and the total order swaps
the answers in every node of the decision tree.
-/

@[expose] public section

namespace TapeMerge

/-- A reply worth s minus one on every fresh query proves score s if
the initial public information admits two distinct completions. -/
theorem Score.byAnswers {m n s : ℕ} {P D : Word → Prop}
    (diff : ∃ u v, P u ∧ P v ∧ ∃ i, 1 ≤ i ∧ i ≤ m ∧ u i ≠ v i)
    (answers : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      (∃ u, P u ∧ j ≤ u i) → (∃ v, P v ∧ v i < j) →
      Score m n (fun w => P w ∧ j ≤ w i) D (s - 1) ∨
      Score m n (fun w => P w ∧ w i < j) D (s - 1)) : Score m n P D s := by
  intro T hT
  induction T with
  | leaf =>
    obtain ⟨u, v, hu, hv, i, hi, hi', hne⟩ := diff
    rw [Solves] at hT
    exact (hne (hT u v hu hv i hi hi')).elim
  | ask i j l r il ir =>
    rw [Solves] at hT
    obtain ⟨hi, hi', hj, hj', hl, hr⟩ := hT
    by_cases yes : ∃ u, P u ∧ j ≤ u i
    · by_cases no : ∃ v, P v ∧ v i < j
      · rcases answers i j hi hi' hj hj' yes no with h | h
        · obtain ⟨w, ⟨hw, hjw⟩, hd, hs⟩ := h l hl
          refine ⟨w, hw, hd, ?_⟩
          rw [cost, ite_eq_left hjw]
          omega
        · obtain ⟨w, ⟨hw, hwj⟩, hd, hs⟩ := h r hr
          refine ⟨w, hw, hd, ?_⟩
          rw [cost, ite_eq_right (Nat.not_le.mpr hwj)]
          omega
      · have forced : ∀ w, P w → j ≤ w i := fun w h => Nat.le_of_not_gt (fun h' => no ⟨w, h, h'⟩)
        obtain ⟨w, hw, hd, hs⟩ := il (hl.restrict fun w h => ⟨h, forced w h⟩)
        refine ⟨w, hw, hd, ?_⟩
        rw [cost, ite_eq_left (forced w hw)]
        omega
    · have forced : ∀ w, P w → ¬ j ≤ w i := fun w h h' => yes ⟨w, h, h'⟩
      obtain ⟨w, hw, hd, hs⟩ := ir (hr.restrict fun w h => ⟨h, Nat.lt_of_not_ge (forced w h)⟩)
      refine ⟨w, hw, hd, ?_⟩
      rw [cost, ite_eq_right (forced w hw)]
      omega

/-- Reverse both lists and the total order. A rank counts the B keys
which lay above the corresponding A key before reversal. -/
def rev (m n : ℕ) (w : Word) : Word := fun i => n - w (m + 1 - i)

/-- Reversing a merge yields a legal merge of the same lengths. -/
theorem Valid.rev {m n : ℕ} {w : Word} (h : Valid m n w) : Valid m n (rev m n w) := by
  constructor
  · intro i _ _
    exact Nat.sub_le _ _
  · intro i j hi hij hj
    have := h.2 (m + 1 - j) (m + 1 - i) (by omega) (by omega) (by omega)
    unfold TapeMerge.rev
    omega

private def mirror (m n : ℕ) : Tree → Tree
  | .leaf => .leaf
  | .ask i j l r => .ask (m + 1 - i) (n + 1 - j) (mirror m n r) (mirror m n l)

private theorem mirror_solves {m n : ℕ} {P Q : Word → Prop}
    (valid : ∀ w, P w → Valid m n w) (pub : ∀ w, P w → Q (rev m n w))
    (T : Tree) (hT : Solves m n Q T) :
    Solves m n P (mirror m n T) ∧
      ∀ w, P w → cost w (mirror m n T) = cost (rev m n w) T := by
  induction T generalizing P Q with
  | leaf =>
    rw [Solves] at hT
    rw [mirror, Solves]
    refine ⟨?_, fun _ _ => rfl⟩
    intro u v hu hv i hi hi'
    have h := hT _ _ (pub u hu) (pub v hv) (m + 1 - i) (by omega) (by omega)
    unfold rev at h
    rw [show m + 1 - (m + 1 - i) = i by omega] at h
    have := (valid u hu).1 i hi hi'
    have := (valid v hv).1 i hi hi'
    omega
  | ask i j l r il ir =>
    rw [Solves] at hT
    obtain ⟨hi, hi', hj, hj', hl, hr⟩ := hT
    rw [mirror, Solves]
    have swap : ∀ w : Word, n + 1 - j ≤ w (m + 1 - i) ↔ rev m n w i < j := by
      intro w
      unfold rev
      omega
    obtain ⟨sl, cl⟩ := ir (P := fun w => P w ∧ n + 1 - j ≤ w (m + 1 - i))
      (fun w hw => valid w hw.1) (fun w hw => ⟨pub w hw.1, (swap w).mp hw.2⟩) hr
    obtain ⟨sr, cr⟩ := il (P := fun w => P w ∧ w (m + 1 - i) < n + 1 - j)
      (fun w hw => valid w hw.1) (fun w hw => ⟨pub w hw.1, by
        have := swap w
        have := hw.2
        omega⟩) hl
    refine ⟨⟨by omega, by omega, by omega, by omega, sl, sr⟩, ?_⟩
    intro w hw
    rw [cost, cost]
    by_cases h : n + 1 - j ≤ w (m + 1 - i)
    · rw [ite_eq_left h, ite_eq_right (Nat.not_le.mpr ((swap w).mp h)), cl w ⟨hw, h⟩]
    · have he := swap w
      rw [ite_eq_right h, ite_eq_left (show j ≤ rev m n w i by omega),
        cr w ⟨hw, Nat.lt_of_not_ge h⟩]

/-- Transport a score to the reversed public and private requirements. -/
theorem Score.reverse {m n s : ℕ} {P D Q E : Word → Prop}
    (h : Score m n P D s) (valid : ∀ w, P w → Valid m n w)
    (pub : ∀ w, P w → Q (rev m n w))
    (priv : ∀ w, P w → D w → E (rev m n w)) : Score m n Q E s := by
  intro T hT
  obtain ⟨hs, hc⟩ := mirror_solves valid pub T hT
  obtain ⟨w, hw, hd, hcost⟩ := h _ hs
  rw [hc w hw] at hcost
  exact ⟨_, pub w hw, priv w hw hd, hcost⟩

end TapeMerge
