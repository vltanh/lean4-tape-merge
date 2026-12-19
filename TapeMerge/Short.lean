module

public import TapeMerge.Band

/-!
# Short rows of the affine induction

A prefix of fixed size leaves a suffix in the indicated band. Its first
mark may carry a fact from the parent or record the answer to a query.
For an empty prefix the suffix is the whole state, with a new mark.
-/

@[expose] public section

namespace TapeMerge

/-- A prefix l and a suffix in band r, sharing c keys. -/
structure Short where
  l : State
  c : ℕ
  r : Band

namespace Short

/-- Only the empty prefix may use the induction hypothesis at equal size. -/
def Premise (a : Short) (m n : ℕ) : Prop :=
  ∀ u v, u + v < m + n ∨ (a.l.m + a.l.n = 0 ∧ u + v = m + n) →
    a.r.fits u v → (a.r.atSize u v).Holds

/-- The number of B keys removed by the cut. -/
def q (a : Short) := a.l.n - a.c

def move (a : Short) (m n : ℕ) :=
  Move.pair a.l (a.r.atSize (m - a.l.m) (n - a.q))

def floor (a : Short) (i : ℕ) :=
  if i ≤ a.l.m then a.l.a.floor i else a.q + a.r.a.floor (i - a.l.m)

def first (a : Short) :=
  if a.l.m = 0 then a.q + a.r.a.bit else a.l.a.bit

def edge (e : Edge) : Bool :=
  e.i ≤ 5 && (e.j == 0 || 1 ≤ e.i)

def sizes (a : Short) : Bool :=
  a.l.m ≤ 29 && a.l.n ≤ 55 && a.c ≤ 1 && a.c ≤ a.l.m && a.c ≤ a.l.n &&
  a.r.gap + a.q ≤ 30 + a.l.m

def ends (a : Short) (f : Band) : Bool :=
  a.l.good && edge f.a && edge f.b && edge a.r.a && decide (a.r.b = f.b) &&
  a.c ≤ a.l.b.bit && a.c ≤ a.r.a.bit &&
  f.a.bit ≤ a.first && f.a.j ≤ a.floor f.a.i

/-- Each answered query pays one unit. A voluntary cut pays none. -/
def check (a : Short) (f : Band) (cost : ℕ) : Bool :=
  a.sizes && a.ends f &&
  f.w + 31 * (a.l.m : ℤ) - 19 * a.q ≤ a.r.w &&
  a.l.m + a.q + a.r.d ≤ a.l.s + f.d + cost &&
  (0 < a.l.m + a.l.n || (f.a.j == 0 && 0 < a.r.a.j))

theorem more {a : Short} {f : Band} {cost : ℕ}
    (ok : a.check f cost = true) (empty : a.l.m + a.l.n = 0) :
    f.a.j = 0 ∧ 0 < a.r.a.j ∧ a.r.b = f.b := by
  simp only [check, ends, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  refine ⟨by omega, by omega, ok.1.1.1.2.1.1.1.1.2⟩

private theorem good {e g : Edge} {m n d : ℕ} (he : edge e = true) (hg : edge g = true)
    (hm : 5 ≤ m) : (State.mk m n e g d).good = true := by
  simp only [edge, State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at he hg ⊢
  constructor <;> omega

private theorem move_floor {a : Short} {m n i : ℕ} {f : Band} (hn : a.q ≤ n) :
    (a.move m n).floor (f.atSize m n) i = a.floor i := by
  unfold Move.floor Short.floor
  change (if i ≤ a.l.m then a.l.a.floor i else
    n - (n - a.q) + a.r.a.floor (i - a.l.m)) = _
  rw [show n - (n - a.q) = a.q by omega]

private theorem valid {a : Short} {f : Band} {m n cost : ℕ}
    (ok : a.check f cost = true) (la : a.l.Holds) (ra : a.Premise m n)
    (hf : f.fits m n) (hm : 56 ≤ m) (hn : 31 * m ≤ 19 * n + 110) :
    (a.move m n).Holds ∧
    (a.move m n).check (f.atSize m n) ((f.atSize m n).s - cost) = true := by
  simp only [check, sizes, ends, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨sz, en⟩, weight⟩, score⟩, _⟩ := ok
  obtain ⟨⟨⟨⟨⟨hx, hy⟩, _⟩, hcx⟩, hcy⟩, gap⟩ := sz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨gl, ga⟩, gb⟩, gr⟩, rb⟩, cl⟩, cr⟩, first⟩, mark⟩ := en
  have d : 30 + m ≤ n := by omega
  have hq : a.q + a.c = a.l.n := by unfold q; omega
  have hu : 27 ≤ m - a.l.m := by omega
  have hv : a.q ≤ n := by omega
  constructor
  · refine ⟨la, ra (m - a.l.m) (n - a.q) (by omega) ?_⟩
    unfold Band.fits at hf
    exact ⟨by omega, by omega, by omega⟩
  · have gp : (f.atSize m n).good = true := good ga gb (by omega)
    have gs : (a.r.atSize (m - a.l.m) (n - a.q)).good = true :=
      good gr (rb.symm ▸ gb) (by omega)
    have bi : f.b.i ≤ m - a.l.m := by
      simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at gb
      omega
    have he : (a.move m n).first (f.atSize m n) = a.first := by
      change (if a.l.m = 0 then n - (n - a.q) + a.r.a.bit else a.l.a.bit) = _
      rw [show n - (n - a.q) = a.q by omega]
      rfl
    have hb : (a.move m n).rFloor (f.atSize m n) f.b.i = f.b.j := by
      unfold Move.rFloor
      rw [ite_eq_left (show f.b.i ≤ (a.move m n).right.m from bi)]
      change a.r.b.floor f.b.i = _
      rw [rb]
      simp [Edge.floor]
    have he' : (a.move m n).last (f.atSize m n) = f.b.bit := by
      unfold Move.last
      rw [ite_eq_right (show (a.move m n).right.m ≠ 0 from (by omega : m - a.l.m ≠ 0))]
      change a.r.b.bit = _
      rw [rb]
    have hmark := move_floor (m := m) (f := f) (i := f.a.i) hv
    unfold Move.check
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    have hc : (a.move m n).shared (f.atSize m n) = a.c := by
      change a.l.n + (n - a.q) - n = a.c
      omega
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨gp, gl⟩, gs⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · change a.l.m + (m - a.l.m) = m
      omega
    · change a.l.n ≤ n
      omega
    · exact Nat.sub_le _ _
    · change n ≤ a.l.n + (n - a.q)
      omega
    · rw [hc]
      exact cl
    · rw [hc]
      exact cr
    · rw [he]
      exact first
    · rw [he']
      exact le_rfl
    · change f.a.j ≤ (a.move m n).floor _ f.a.i
      rw [hmark]
      exact mark
    · change f.b.j ≤ (a.move m n).rFloor _ f.b.i
      rw [hb]
    · change m + n - 1 - f.d - cost ≤ a.l.s + (m - a.l.m + (n - a.q) - 1 - a.r.d)
      omega

end Short

/-- A high reply from b and a low reply from a must meet. The lengths
m and n cancel because the high prefix contains the queried row. -/
def shortCheck (f : Band) (a b : Short) (i : ℕ) : Bool :=
  a.check f 1 && b.check f 1 && 1 ≤ i && i ≤ 27 && i ≤ b.l.m &&
  b.l.n ≤ max (a.floor i) (f.a.floor i) + b.l.b.floor (b.l.m + 1 - i)

/-- A checked short row covers every fresh query on that row. -/
theorem shortAnswers {f : Band} {a b : Short} {m n i j : ℕ}
    (ok : shortCheck f a b i = true)
    (la : a.l.Holds) (ra : a.Premise m n) (lb : b.l.Holds) (rb : b.Premise m n)
    (hf : f.fits m n) (hm : 56 ≤ m) (hn : 31 * m ≤ 19 * n + 110)
    (yes : ∃ u, (f.atSize m n).pub u ∧ j ≤ u i)
    (no : ∃ v, (f.atSize m n).pub v ∧ v i < j) : (f.atSize m n).answers i j := by
  simp only [shortCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ca, cb⟩, hi⟩, hi'⟩, hib⟩, cover⟩ := ok
  obtain ⟨va, ka⟩ := Short.valid ca la ra hf hm hn
  obtain ⟨vb, kb⟩ := Short.valid cb lb rb hf hm hn
  simp only [Short.check, Short.sizes, Bool.and_eq_true, decide_eq_true_eq] at ca cb
  have gp : (f.atSize m n).good = true := by
    simp only [Move.check, Bool.and_eq_true] at ka
    exact ka.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hqa : a.q ≤ n := by unfold Short.q; omega
  have hxb : b.l.m ≤ m := by omega
  have high : (b.move m n).rFloor (f.atSize m n) (m + 1 - i) =
      n - b.l.n + b.l.b.floor (b.l.m + 1 - i) := by
    unfold Move.rFloor
    rw [ite_eq_right (show ¬ m + 1 - i ≤ (b.move m n).right.m from
      (by omega : ¬ m + 1 - i ≤ m - b.l.m))]
    change n - b.l.n + b.l.b.floor (m + 1 - i - (m - b.l.m)) = _
    rw [show m + 1 - i - (m - b.l.m) = b.l.m + 1 - i by omega]
  apply Row.answers (r := ⟨i, a.move m n, b.move m n⟩) va vb _ gp hi le_rfl le_rfl yes no
  simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨le_rfl, by dsimp [Band.atSize]; omega⟩, ka⟩, kb⟩, ?_⟩
  change n ≤ max ((a.move m n).floor (f.atSize m n) i) (f.a.floor i) +
    max ((b.move m n).rFloor (f.atSize m n) (m + 1 - i)) (f.b.floor (m + 1 - i))
  rw [Short.move_floor hqa, high]
  omega

/-- A short voluntary cut applies to the entire state. -/
theorem shortVoluntary {f : Band} {a : Short} {m n : ℕ}
    (ok : a.check f 0 = true) (la : a.l.Holds) (ra : a.Premise m n)
    (hf : f.fits m n) (hm : 56 ≤ m) (hn : 31 * m ≤ 19 * n + 110) :
    (f.atSize m n).Holds := by
  obtain ⟨v, k⟩ := Short.valid ok la ra hf hm hn
  exact State.voluntary _ _ v k

end TapeMerge
