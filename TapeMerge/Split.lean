module

public import TapeMerge.Basic

/-!
# Splits with a private common endpoint

An entry in the suffix is shifted by the number of unshared prefix B keys.
For a shared cut, the pivot may lie inside a public completion of either child.
The other child's private endpoint then makes the combined ranks monotone.
-/

@[expose] public section

namespace TapeMerge

/-- Place the prefix of length x before the suffix with rank offset q. -/
def join (x q : ℕ) (w z : Word) : Word :=
  fun i => if i ≤ x then w i else q + z (i - x)

/-- For a shared cut it suffices that either the prefix ends in B or
the suffix starts in B. For a plain cut take c = 0. -/
theorem join_valid {x y u v m n c : ℕ} {w z : Word}
    (hm : x + u = m) (hn : y - c + v = n) (hc : c ≤ v)
    (vw : Valid x y w) (vz : Valid u v z)
    (ends : (0 < x → w x ≤ y - c) ∨ (0 < u → c ≤ z 1)) :
    Valid m n (join x (y - c) w z) := by
  constructor
  · intro i hi hi'
    unfold join
    split
    · have := vw.1 i hi (by assumption)
      omega
    · have := vz.1 (i - x) (by omega) (by omega)
      omega
  · intro i j hi hij hj
    unfold join
    split <;> split
    · exact vw.2 i j hi hij (by assumption)
    · rcases ends with h | h
      · have hw := vw.2 i x hi (by assumption) le_rfl
        have := h (by omega)
        omega
      · have hz := vz.2 1 (j - x) le_rfl (by omega) (by omega)
        have hw := vw.1 i hi (by assumption)
        have := h (by omega)
        omega
    · omega
    · exact Nat.add_le_add_left (vz.2 (i - x) (j - x) (by omega) (by omega) (by omega)) _

/-- A solving tree works on every smaller public input set. -/
theorem Solves.restrict {m n : ℕ} {P Q : Word → Prop} {T : Tree}
    (h : Solves m n P T) (sub : ∀ w, Q w → P w) : Solves m n Q T := by
  induction T generalizing P Q with
  | leaf =>
    rw [Solves] at h ⊢
    exact fun u v hu hv => h u v (sub _ hu) (sub _ hv)
  | ask i j l r il ir =>
    rw [Solves] at h ⊢
    obtain ⟨hi, hi', hj, hj', hl, hr⟩ := h
    exact ⟨hi, hi', hj, hj', il hl (fun w hw => ⟨sub w hw.1, hw.2⟩),
      ir hr (fun w hw => ⟨sub w hw.1, hw.2⟩)⟩

/-- Relaxing public information or private requirements preserves a lower bound. -/
theorem Score.weaken {m n s r : ℕ} {P D Q E : Word → Prop}
    (h : Score m n P D s) (pub : ∀ w, P w → Q w)
    (priv : ∀ w, P w → D w → E w) (le : r ≤ s) : Score m n Q E r := by
  intro T hT
  obtain ⟨w, hw, hd, hs⟩ := h T (hT.restrict pub)
  exact ⟨w, pub w hw, priv w hw hd, Nat.le_trans le hs⟩

/-- A valid public problem with a score has at least one intended completion. -/
theorem Score.witness {m n s : ℕ} {P D : Word → Prop}
    (h : Score m n P D s)
    (valid : ∀ w, P w → Valid m n w) : ∃ w, P w ∧ D w := by
  obtain ⟨T, hT, _⟩ := tapeUpper m n
  obtain ⟨w, hw, hd, _⟩ := h T (hT.restrict valid)
  exact ⟨w, hw, hd⟩

/-- Some answer to every legal query retains a score of s minus one. -/
theorem Score.answer {m n s i j : ℕ} {P D : Word → Prop}
    (h : Score m n P D s) (hi : 1 ≤ i) (hi' : i ≤ m) (hj : 1 ≤ j) (hj' : j ≤ n) :
    Score m n (fun w => P w ∧ j ≤ w i) D (s - 1) ∨
      Score m n (fun w => P w ∧ w i < j) D (s - 1) := by
  classical
  by_contra fail
  obtain ⟨hl, hr⟩ := not_or.mp fail
  unfold Score at hl hr
  obtain ⟨l, hl⟩ := Classical.not_forall.mp hl
  obtain ⟨r, hr⟩ := Classical.not_forall.mp hr
  obtain ⟨sl, hl⟩ := not_imp.mp hl
  obtain ⟨sr, hr⟩ := not_imp.mp hr
  obtain ⟨w, hw, hd, hs⟩ := h (.ask i j l r) (by
    rw [Solves]
    exact ⟨hi, hi', hj, hj', sl, sr⟩)
  rw [cost] at hs
  split at hs
  · exact hl ⟨w, ⟨hw, by assumption⟩, hd, by omega⟩
  · exact hr ⟨w, ⟨hw, by omega⟩, hd, by omega⟩

/-- **Splitting lemma** (`glue`). A voluntary cut adds the scores.
The two embeddings of public completions use a private completion on
the opposite side. The final input meets both private requirements. -/
theorem Score.split {x y u v m n c s t : ℕ} {L A R B P D : Word → Prop}
    (hl : Score x y L A s) (hr : Score u v R B t)
    (hm : x + u = m) (hn : y - c + v = n)
    (vl : ∀ w, L w → Valid x y w) (vr : ∀ z, R z → Valid u v z)
    (pub : ∀ w z, L w → R z → A w ∨ B z → P (join x (y - c) w z))
    (priv : ∀ w z, L w → R z → A w → B z → D (join x (y - c) w z)) :
    Score m n P D (s + t) := by
  intro T hT
  induction T generalizing L R P s t with
  | leaf =>
    rw [Solves] at hT
    obtain ⟨z, hz, dz⟩ := hr.witness vr
    have left : Solves x y L .leaf := by
      rw [Solves]
      intro w w' hw hw' i hi hi'
      have eq := hT _ _ (pub w z hw hz (.inr dz)) (pub w' z hw' hz (.inr dz))
        i hi (by omega)
      simpa only [join, ite_eq_left hi'] using eq
    obtain ⟨w, hw, dw, hs⟩ := hl .leaf left
    have right : Solves u v R .leaf := by
      rw [Solves]
      intro a b ha hb i hi hi'
      have eq := hT _ _ (pub w a hw ha (.inl dw)) (pub w b hw hb (.inl dw))
        (x + i) (by omega) (by omega)
      have hix : ¬ x + i ≤ x := by omega
      simp only [join, ite_eq_right hix, Nat.add_sub_cancel_left] at eq
      exact Nat.add_left_cancel eq
    obtain ⟨_, _, _, ht⟩ := hr .leaf right
    refine ⟨_, pub w z hw hz (.inl dw), priv w z hw hz dw dz, ?_⟩
    rw [cost] at hs ht ⊢
    omega
  | ask i j l r il ir =>
    rw [Solves] at hT
    obtain ⟨hi, hi', hj, hj', left, right⟩ := hT
    by_cases hx : i ≤ x
    · by_cases hy : j ≤ y
      · rcases hl.answer hi hx hj hy with yes | no
        · obtain ⟨w, ⟨hw, hw'⟩, hd, hs⟩ := il yes hr (fun w h => vl w h.1) vr
            (fun w z h g a => ⟨pub w z h.1 g a, by simp only [join, ite_eq_left hx]; exact h.2⟩)
            (fun w z h g => priv w z h.1 g) left
          refine ⟨w, hw, hd, ?_⟩
          rw [cost, ite_eq_left hw']
          omega
        · obtain ⟨w, ⟨hw, hw'⟩, hd, hs⟩ := ir no hr (fun w h => vl w h.1) vr
            (fun w z h g a => ⟨pub w z h.1 g a, by simp only [join, ite_eq_left hx]; exact h.2⟩)
            (fun w z h g => priv w z h.1 g) right
          refine ⟨w, hw, hd, ?_⟩
          rw [cost, ite_eq_right (Nat.not_le.mpr hw')]
          omega
      · obtain ⟨w, ⟨hw, hw'⟩, hd, hs⟩ := ir hl hr vl vr
          (fun w z h g a => ⟨pub w z h g a, by
            simp only [join, ite_eq_left hx]
            have := (vl w h).1 i hi hx
            omega⟩) priv right
        refine ⟨w, hw, hd, ?_⟩
        rw [cost, ite_eq_right (Nat.not_le.mpr hw')]
        omega
    · by_cases hy : j ≤ y - c
      · obtain ⟨w, ⟨hw, hw'⟩, hd, hs⟩ := il hl hr vl vr
          (fun w z h g a => ⟨pub w z h g a, by simp only [join, ite_eq_right hx]; omega⟩) priv left
        refine ⟨w, hw, hd, ?_⟩
        rw [cost, ite_eq_left hw']
        omega
      · rcases hr.answer (i := i - x) (j := j - (y - c)) (by omega) (by omega)
          (by omega) (by omega) with yes | no
        · obtain ⟨w, ⟨hw, hw'⟩, hd, hs⟩ := il hl yes vl (fun z g => vr z g.1)
            (fun w z h g a => ⟨pub w z h g.1 a, by
              simp only [join, ite_eq_right hx]
              have := g.2
              omega⟩) (fun w z h g => priv w z h g.1) left
          refine ⟨w, hw, hd, ?_⟩
          rw [cost, ite_eq_left hw']
          omega
        · obtain ⟨w, ⟨hw, hw'⟩, hd, hs⟩ := ir hl no vl (fun z g => vr z g.1)
            (fun w z h g a => ⟨pub w z h g.1 a, by
              simp only [join, ite_eq_right hx]
              have := g.2
              omega⟩) (fun w z h g => priv w z h g.1) right
          refine ⟨w, hw, hd, ?_⟩
          rw [cost, ite_eq_right (Nat.not_le.mpr hw')]
          omega

end TapeMerge
