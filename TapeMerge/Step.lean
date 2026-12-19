module

public import TapeMerge.Short
public import TapeMerge.Interior

/-!
# Induction over an affine family of score bounds

A cut reduces total length. An answer retained in the same rectangle
reduces the number of unmarked ends. The induction uses both facts,
including when the same row is read from the opposite end.
-/

@[expose] public section

namespace TapeMerge

/-- Each short move needs a finite proof for its prefix and an induction
bound for the suffix. -/
def CoverValid (M : Band → Prop) : List (Short × Short) → Prop
  | [] => True
  | (a, b) :: rs => a.l.Holds ∧ M a.r ∧ b.l.Holds ∧ M b.r ∧ CoverValid M rs

def coverRows (f : Band) (i : ℕ) : List (Short × Short) → Bool
  | [] => i == 28
  | (a, b) :: rs => shortCheck f a b i && coverRows f (i + 1) rs

def coverCheck (f l r L R : Band) (rows : List (Short × Short)) : Bool :=
  f.a.j ≤ 8 && f.b.j ≤ 8 && interiorCheck f l r L R && coverRows f 1 rows

/-- One orientation of the row strategy, including the interior allocations. -/
inductive Cover (M : Band → Prop) (f : Band) : Prop where
  | mk (l r L R : Band) (rows : List (Short × Short))
      (ok : coverCheck f l r L R rows = true)
      (valid : M l ∧ M r ∧ M L ∧ M R ∧ CoverValid M rows)

/-- A voluntary cut at either end settles the entire state.
A query strategy must cover both orientations. -/
inductive Step (M : Band → Prop) (f : Band) : Prop where
  | voluntary (a : Short) (ok : a.check f 0 = true) (valid : a.l.Holds ∧ M a.r)
  | voluntaryFlip (a : Short) (ok : a.check f.flip 0 = true) (valid : a.l.Holds ∧ M a.r)
  | answers (left : Cover M f) (right : Cover M f.flip)

private def blank (e : Edge) : ℕ := if e.j = 0 then 1 else 0

private def rank (f : Band) (m n : ℕ) : ℕ :=
  3 * (m + n) + blank f.a + blank f.b

private def Prev (M : Band → Prop) (f : Band) (m n : ℕ) : Prop :=
  ∀ g, M g → ∀ u v, rank g u v < rank f m n → g.fits u v → (g.atSize u v).Holds

private theorem Prev.flip {M : Band → Prop} {f : Band} {m n : ℕ}
    (prev : Prev M f m n) : Prev M f.flip m n := by
  intro g hg u v lt
  apply prev g hg u v
  simp only [rank, Band.flip] at lt ⊢
  omega

private theorem Prev.smaller {M : Band → Prop} {f : Band} {m n : ℕ}
    (prev : Prev M f m n) (g : Band) (hg : M g) : g.IH m n := by
  intro u v lt
  apply prev g hg u v
  unfold rank blank
  split <;> split <;> split <;> split <;> omega

private theorem Prev.short {M : Band → Prop} {f : Band} {m n cost : ℕ} {a : Short}
    (prev : Prev M f m n) (hg : M a.r) (ok : a.check f cost = true) : a.Premise m n := by
  intro u v lt
  rcases lt with h | ⟨empty, h⟩
  · exact prev.smaller a.r hg u v h
  obtain ⟨ha, he, hb⟩ := Short.more ok empty
  apply prev a.r hg u v
  unfold rank
  rw [hb, h]
  have h₁ : blank f.a = 1 := by simp [blank, ha]
  have h₂ : blank a.r.a = 0 := by simp [blank, Nat.ne_of_gt he]
  omega

private theorem public_rev {p : State} {w : Word} (good : p.good = true)
    (hw : p.pub w) : p.flip.pub (rev p.m p.n w) := by
  simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at good
  refine ⟨hw.1.rev, ?_, ?_⟩
  · simp only [State.flip, rev]
    intro hj
    have := hw.2.2 hj
    omega
  · simp only [State.flip, rev]
    intro hj
    rw [show p.m + 1 - (p.m + 1 - p.a.i) = p.a.i by omega]
    have := hw.2.1 hj
    have := hw.1.1 p.a.i (by omega) (by omega)
    omega

private theorem private_rev {p : State} {w : Word} (hw : p.pub w)
    (hd : p.priv w) : p.flip.priv (rev p.m p.n w) := by
  simp only [State.priv, State.flip, rev, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  intro hm
  have := hd hm
  have := hw.1.1 1 le_rfl hm
  constructor <;> omega

private theorem reverse_response {p : State} {i j : ℕ}
    (good : p.good = true) (hj : 1 ≤ j) (hj' : j ≤ p.n)
    (h : p.flip.answers (p.m + 1 - i) (p.n + 1 - j)) : p.answers i j := by
  have gf : p.flip.good = true := by
    simp only [State.good, State.flip, Bool.and_eq_true] at good ⊢
    exact ⟨good.2, good.1⟩
  rcases h with h | h
  · right
    refine h.reverse (fun _ hw => hw.1.1) ?_ (fun _ hw hd => private_rev hw.1 hd)
    intro w hw
    refine ⟨public_rev gf hw.1, ?_⟩
    change p.n - w (p.m + 1 - i) < j
    have := hw.2
    omega
  · left
    refine h.reverse (fun _ hw => hw.1.1) ?_ (fun _ hw hd => private_rev hw.1 hd)
    intro w hw
    refine ⟨public_rev gf hw.1, ?_⟩
    change j ≤ p.n - w (p.m + 1 - i)
    have := hw.2
    omega

private theorem short_rows {M : Band → Prop} {f : Band} {m n i j start : ℕ}
    {rows : List (Short × Short)} (prev : Prev M f m n)
    (ok : coverRows f start rows = true) (valid : CoverValid M rows)
    (hf : f.fits m n) (hm : 56 ≤ m) (hn : 31 * m ≤ 19 * n + 110)
    (hs : start ≤ i) (hi : i ≤ 27)
    (yes : ∃ u, (f.atSize m n).pub u ∧ j ≤ u i)
    (no : ∃ v, (f.atSize m n).pub v ∧ v i < j) : (f.atSize m n).answers i j := by
  induction rows generalizing start with
  | nil =>
    simp only [coverRows, beq_iff_eq] at ok
    omega
  | cons pair rs ih =>
    obtain ⟨a, b⟩ := pair
    rw [coverRows, Bool.and_eq_true] at ok
    rw [CoverValid] at valid
    obtain ⟨la, ra, lb, rb, tail⟩ := valid
    by_cases h : start = i
    · subst start
      have ab := ok.1
      simp only [shortCheck, Bool.and_eq_true, and_assoc] at ab
      exact shortAnswers ok.1 la (prev.short ra ab.1) lb (prev.short rb ab.2.1)
        hf hm hn yes no
    · exact ih ok.2 tail (by omega)

private theorem Cover.half {M : Band → Prop} {f : Band} {m n i j : ℕ}
    (cover : Cover M f) (prev : Prev M f m n)
    (hf : f.fits m n) (hm : 56 ≤ m) (hn : 31 * m ≤ 19 * n + 110)
    (hi : 1 ≤ i) (hi' : 2 * i ≤ m + 1) (hj : 1 ≤ j) (hj' : j ≤ n)
    (yes : ∃ u, (f.atSize m n).pub u ∧ j ≤ u i)
    (no : ∃ v, (f.atSize m n).pub v ∧ v i < j) : (f.atSize m n).answers i j := by
  obtain ⟨l, r, L, R, rows, ok, ml, mr, mL, mR, valid⟩ := cover
  simp only [coverCheck, Bool.and_eq_true] at ok
  by_cases h : i ≤ 27
  · exact short_rows prev ok.2 valid hf hm hn hi h yes no
  · exact interior ok.1.2 (prev.smaller l ml) (prev.smaller r mr) (prev.smaller L mL)
      (prev.smaller R mR) hf hm hn (by omega) hi' hj hj'

private theorem Cover.ambiguous {M : Band → Prop} {f : Band} {m n : ℕ}
    (cover : Cover M f) (hf : f.fits m n) (hm : 56 ≤ m) : (f.atSize m n).ambiguous = true := by
  obtain ⟨_, _, _, _, _, ok, _⟩ := cover
  simp only [coverCheck, interiorCheck, Interior.edge, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at ok
  unfold Band.fits at hf
  have h : (f.atSize m n).good = true := by
    unfold Band.atSize
    simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor <;> omega
  simp only [State.ambiguous, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨h, (by dsimp [Band.atSize]; omega)⟩, ?_⟩, Or.inl ?_⟩
  · dsimp [Band.atSize]
    omega
  · dsimp [Band.atSize]
    have := f.a.floor_le 1
    omega

private theorem Step.high {M : Band → Prop} {f : Band} {m n : ℕ}
    (step : Step M f) (prev : Prev M f m n)
    (hf : f.fits m n) (hm : 56 ≤ m) (hn : 31 * m ≤ 19 * n + 110) :
    (f.atSize m n).Holds := by
  cases step with
  | voluntary a ok h =>
    exact shortVoluntary ok h.1 (prev.short h.2 ok) hf hm hn
  | voluntaryFlip a ok h =>
    have hrev := shortVoluntary ok h.1 (prev.flip.short h.2 ok) hf hm hn
    apply hrev.flip
    simp only [Short.check, Short.ends, Short.edge, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at ok
    unfold Band.atSize
    simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor <;> omega
  | answers l r =>
    have h := l.ambiguous hf hm
    have good : (f.atSize m n).good = true := by
      simp only [State.ambiguous, Bool.and_eq_true, and_assoc] at h
      exact h.1
    apply Score.byAnswers (State.diff h)
    intro i j hi hi' hj hj' yes no
    change 1 ≤ i at hi
    change i ≤ m at hi'
    change j ≤ n at hj'
    by_cases le : 2 * i ≤ m + 1
    · exact l.half prev hf hm hn hi le hj hj' yes no
    · apply reverse_response good hj hj'
      apply r.half prev.flip hf hm hn (by dsimp [Band.atSize]; omega)
        (by dsimp [Band.atSize]; omega) (by dsimp [Band.atSize]; omega)
        (by dsimp [Band.atSize]; omega)
      · obtain ⟨v, hv, hlt⟩ := no
        refine ⟨_, public_rev good hv, ?_⟩
        change n + 1 - j ≤ n - v (m + 1 - (m + 1 - i))
        rw [show m + 1 - (m + 1 - i) = i by omega]
        omega
      · obtain ⟨u, hu, hle⟩ := yes
        refine ⟨_, public_rev good hu, ?_⟩
        change n - u (m + 1 - (m + 1 - i)) < n + 1 - j
        rw [show m + 1 - (m + 1 - i) = i by omega]
        omega

/-- Affine induction from the low-length argument, the finite boundary,
and the row certificates for each band. -/
theorem bandInduction (Member : Band → Prop)
    (low : ∀ f, Member f → ∀ m n, f.fits m n → 19 * n + 110 < 31 * m →
      (∀ g, Member g → g.IH m n) → (f.atSize m n).Holds)
    (base : ∀ f, Member f → ∀ m n, f.fits m n → 31 * m ≤ 19 * n + 110 →
      m < 56 → (f.atSize m n).Holds)
    (steps : ∀ f, Member f → Step Member f) :
    ∀ f, Member f → ∀ m n, f.fits m n → (f.atSize m n).Holds := by
  intro f member m n hf
  generalize hk : rank f m n = k
  induction k using Nat.strong_induction_on generalizing f m n with
  | ind k ih =>
    have prev : Prev Member f m n := by
      intro g mg u v lt hg
      exact ih (rank g u v) (by omega) g mg u v hg rfl
    by_cases hn : 31 * m ≤ 19 * n + 110
    · by_cases hm : 56 ≤ m
      · exact (steps f member).high prev hf hm hn
      · exact base f member m n hf hn (by omega)
    · exact low f member m n hf (by omega) prev.smaller

end TapeMerge
