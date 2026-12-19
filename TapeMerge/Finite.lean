module

public import TapeMerge.Responses
public import TapeMerge.State

/-!
# Finite deductions from rank bounds

For a possible response, the two floors give lower bounds on the numbers
of B keys before and after an A key. A low response supplies a prefix of
columns and a high response supplies a suffix. Monotonicity extends coverage
at opposite corners to an interval of rows.
-/

@[expose] public section

namespace TapeMerge

theorem Edge.floor_le (a : Edge) (i : ℕ) : a.floor i ≤ a.j := by
  unfold Edge.floor
  split <;> omega

theorem Edge.floor_mono (a : Edge) {i j : ℕ} (h : i ≤ j) : a.floor i ≤ a.floor j := by
  unfold Edge.floor
  split <;> split <;> omega

theorem State.floor_le {p : State} {w : Word} (h : p.pub w) (g : p.good = true)
    {i : ℕ} (hi : i ≤ p.m) : p.a.floor i ≤ w i := by
  simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at g
  unfold Edge.floor
  split
  · by_cases hj : 0 < p.a.j
    · have := h.2.1 hj
      have := h.1.2 p.a.i i (by omega) (by assumption) hi
      omega
    · omega
  · omega

theorem State.rFloor_le {p : State} {w : Word} (h : p.pub w) (g : p.good = true)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ p.m) : w i + p.b.floor (p.m + 1 - i) ≤ p.n := by
  simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at g
  have := h.1.1 i hi hi'
  unfold Edge.floor
  split
  · by_cases hj : 0 < p.b.j
    · have := h.2.2 hj
      have := h.1.2 i (p.m + 1 - p.b.i) hi (by omega) (by omega)
      omega
    · omega
  · omega

/-- Read both marks and endpoint requirements from the opposite side. -/
theorem State.Holds.flip {p : State} (h : p.Holds) (good : p.good = true) : p.flip.Holds := by
  simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at good
  unfold State.Holds at h ⊢
  refine h.reverse (fun _ hw => hw.1) ?_ ?_
  · intro w hw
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
  · intro w hw hd
    simp only [State.priv, State.flip, rev, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    intro hm
    have := hd hm
    have := hw.1.1 1 le_rfl hm
    constructor <;> omega

/-- The extreme public words can be distinguished at one end. -/
def State.ambiguous (p : State) : Bool :=
  p.good && 1 ≤ p.m && p.a.j + p.b.j ≤ p.n &&
  (p.a.floor 1 + p.b.j < p.n || p.a.j + p.b.floor 1 < p.n)

theorem State.diff {p : State} (h : p.ambiguous = true) :
    ∃ u v, p.pub u ∧ p.pub v ∧ ∃ i, 1 ≤ i ∧ i ≤ p.m ∧ u i ≠ v i := by
  simp only [State.ambiguous, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨g, hm⟩, hn⟩, d⟩ := h
  simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at g
  refine ⟨p.a.floor, fun i => p.n - p.b.floor (p.m + 1 - i), ?_, ?_, ?_⟩
  · refine ⟨⟨fun i _ _ => ?_, fun i j _ hij _ => p.a.floor_mono hij⟩, ?_, ?_⟩
    · have := p.a.floor_le i
      omega
    · simp [Edge.floor]
    · have := p.a.floor_le (p.m + 1 - p.b.i)
      omega
  · refine ⟨⟨fun _ _ _ => Nat.sub_le _ _, ?_⟩, ?_, ?_⟩
    · intro i j _ hij _
      dsimp only
      have := p.b.floor_mono (i := p.m + 1 - j) (j := p.m + 1 - i) (by omega)
      omega
    · dsimp only
      have := p.b.floor_le (p.m + 1 - p.a.i)
      omega
    · intro hj
      dsimp only
      rw [show p.m + 1 - (p.m + 1 - p.b.i) = p.b.i by omega]
      simp only [Edge.floor, Nat.le_refl, ite_true]
      omega
  · rcases d with h | h
    · refine ⟨1, le_rfl, hm, ?_⟩
      dsimp only
      have := p.b.floor_le (p.m + 1 - 1)
      omega
    · refine ⟨p.m, hm, le_rfl, ?_⟩
      dsimp only
      rw [Nat.add_sub_cancel_left]
      have := p.a.floor_le p.m
      omega

/-- A constant rank sequence certifies a zero target. -/
def State.pureCheck (p : State) : Bool :=
  p.good && p.s == 0 &&
    (p.m == 0 || max p.a.bit p.a.j + max p.b.bit p.b.j ≤ p.n)

theorem State.pure (p : State) (check : p.pureCheck = true) : p.Holds := by
  simp only [State.pureCheck, State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at check
  intro T _
  refine ⟨fun _ => max p.a.bit p.a.j, ?_, ?_, by omega⟩
  · refine ⟨⟨fun _ _ _ => by dsimp only; omega, fun _ _ _ _ _ => le_rfl⟩, ?_, ?_⟩ <;> dsimp only <;> omega
  · intro hm
    dsimp only
    constructor <;> omega

/-- The alternating path and its single adjacent swaps meet the public marks. -/
def State.altCheck (p : State) (d : ℕ) : Bool :=
  p.good && d ≤ 1 && p.m ≤ p.n + d && p.n + d ≤ p.m + 1 &&
    p.s ≤ p.m + p.n - 1 &&
    (p.a.j == 0 || p.a.j + d + 1 ≤ p.a.i) &&
    (p.b.j == 0 || p.m + 1 - p.b.i + 1 + p.b.j ≤ p.n + d) &&
    (p.m == 0 || (p.a.bit ≤ 1 - d && p.m - d + p.b.bit ≤ p.n))

theorem State.alt (p : State) (d : ℕ) (check : p.altCheck d = true) : p.Holds := by
  simp only [State.altCheck, State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at check
  have h : Score p.m p.n p.pub p.priv (p.m + p.n - 1) := by
    apply alternatingScore d (by omega) (by omega) (by omega)
    · intro w hw band
      refine ⟨hw, ?_, ?_⟩
      · intro hj
        have := band p.a.i (by omega) (by omega)
        omega
      · intro hj
        have := band (p.m + 1 - p.b.i) (by omega) (by omega)
        omega
    · intro hm
      dsimp only
      constructor <;> omega
  exact h.weaken (fun _ hw => hw) (fun _ _ hd => hd) (by omega)

/-- A deduction can use a single strengthened state or a cut into two states. -/
inductive Move where
  | one (l : State)
  | pair (l r : State)

def Move.left : Move → State
  | .one l | .pair l _ => l

def Move.right : Move → State
  | .one _ => ⟨0, 0, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0⟩
  | .pair _ r => r

def Move.Holds : Move → Prop
  | .one l => l.Holds
  | .pair l r => l.Holds ∧ r.Holds

/-- A shared B is included in both child lengths. -/
def Move.shared (a : Move) (p : State) : ℕ := a.left.n + a.right.n - p.n

def Move.floor (a : Move) (p : State) (i : ℕ) : ℕ :=
  if i ≤ a.left.m then a.left.a.floor i
  else p.n - a.right.n + a.right.a.floor (i - a.left.m)

def Move.rFloor (a : Move) (p : State) (i : ℕ) : ℕ :=
  if i ≤ a.right.m then a.right.b.floor i
  else p.n - a.left.n + a.left.b.floor (i - a.right.m)

def Move.first (a : Move) (p : State) : ℕ :=
  if a.left.m = 0 then p.n - a.right.n + a.right.a.bit else a.left.a.bit

def Move.last (a : Move) (p : State) : ℕ :=
  if a.right.m = 0 then p.n - a.left.n + a.left.b.bit else a.right.b.bit

/-- Check the lengths, pivot, private ends, inherited marks and total score. -/
def Move.check (a : Move) (p : State) (s : ℕ) : Bool :=
  p.good && a.left.good && a.right.good &&
  a.left.m + a.right.m == p.m &&
  a.left.n ≤ p.n && a.right.n ≤ p.n && p.n ≤ a.left.n + a.right.n &&
  a.shared p ≤ a.left.b.bit && a.shared p ≤ a.right.a.bit &&
  p.a.bit ≤ a.first p && p.b.bit ≤ a.last p &&
  p.a.j ≤ a.floor p p.a.i && p.b.j ≤ a.rFloor p p.b.i &&
  s ≤ a.left.s + a.right.s

/-- Public facts guaranteed by the response, including the rank bounds
at every row, without making the private endpoints public. -/
def Move.pub (a : Move) (p : State) (w : Word) : Prop :=
  p.pub w ∧ ∀ i, 1 ≤ i → i ≤ p.m →
    a.floor p i ≤ w i ∧ w i + a.rFloor p (p.m + 1 - i) ≤ p.n

private theorem Move.join_bounds {a : Move} {p : State} {w z : Word}
    (gl : a.left.good = true) (gr : a.right.good = true)
    (hm : a.left.m + a.right.m = p.m)
    (hl : a.left.n ≤ p.n) (hr : a.right.n ≤ p.n)
    (hw : a.left.pub w) (hz : a.right.pub z)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ p.m) :
    a.floor p i ≤ join a.left.m (p.n - a.right.n) w z i ∧
    join a.left.m (p.n - a.right.n) w z i + a.rFloor p (p.m + 1 - i) ≤ p.n := by
  unfold Move.floor Move.rFloor join
  by_cases hx : i ≤ a.left.m
  · have hi'' : ¬ p.m + 1 - i ≤ a.right.m := by omega
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_right hi'',
      show p.m + 1 - i - a.right.m = a.left.m + 1 - i by omega]
    have := State.rFloor_le hw gl hi hx
    exact ⟨State.floor_le hw gl hx, by omega⟩
  · have hi'' : p.m + 1 - i ≤ a.right.m := by omega
    rw [ite_eq_right hx, ite_eq_right hx, ite_eq_left hi'',
      show p.m + 1 - i = a.right.m + 1 - (i - a.left.m) by omega]
    have hiu : i - a.left.m ≤ a.right.m := by omega
    have := State.floor_le hz gr hiu
    have := State.rFloor_le hz gr (by omega) hiu
    constructor <;> omega

private theorem Move.join_priv {a : Move} {p : State} {w z : Word}
    (hm : a.left.m + a.right.m = p.m)
    (hl : a.left.n ≤ p.n) (hr : a.right.n ≤ p.n)
    (first : p.a.bit ≤ a.first p) (last : p.b.bit ≤ a.last p)
    (hw : a.left.priv w) (hz : a.right.priv z) :
    p.priv (join a.left.m (p.n - a.right.n) w z) := by
  intro h
  unfold Move.first at first
  unfold Move.last at last
  unfold join
  constructor
  · split
    · rw [ite_eq_right (by omega : a.left.m ≠ 0)] at first
      have := hw (by omega)
      omega
    · have h0 : a.left.m = 0 := by omega
      rw [ite_eq_left h0] at first
      rw [h0, Nat.sub_zero]
      have := hz (by omega)
      omega
  · split
    · have h0 : a.right.m = 0 := by omega
      rw [ite_eq_left h0] at last
      rw [show p.m = a.left.m by omega]
      have := hw (by omega)
      omega
    · rw [ite_eq_right (by omega : a.right.m ≠ 0)] at last
      rw [show p.m - a.left.m = a.right.m by omega]
      have := hz (by omega)
      omega

private theorem Move.children {a : Move} (h : a.Holds) : a.left.Holds ∧ a.right.Holds := by
  cases a with
  | one l => exact ⟨h, State.pure _ rfl⟩
  | pair _ _ => exact h

/-- Each checked move supplies its full score under the indicated rank bounds. -/
theorem Move.score {a : Move} {p : State} {s : ℕ}
    (ha : a.Holds) (check : a.check p s = true) : Score p.m p.n (a.pub p) p.priv s := by
  simp only [Move.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨gp, gl⟩, gr⟩, hm⟩, hl⟩, hr⟩, hn⟩, cl⟩, cr⟩, first⟩, last⟩, lo⟩, hi⟩, hs⟩ := check
  obtain ⟨left, right⟩ := Move.children ha
  unfold State.Holds at left right
  have hq : a.left.n - a.shared p = p.n - a.right.n := by unfold Move.shared; omega
  have hc : a.shared p ≤ a.right.n := by unfold Move.shared; omega
  have total : Score p.m p.n (a.pub p) p.priv (a.left.s + a.right.s) := by
    apply left.split right (c := a.shared p) hm (by omega) (fun _ h => h.1) (fun _ h => h.1)
    · intro w z hw hz ends
      have v : Valid p.m p.n (join a.left.m (a.left.n - a.shared p) w z) := by
        apply join_valid hm (by omega) hc hw.1 hz.1
        rcases ends with e | e
        · left
          intro h
          have := e h
          omega
        · right
          intro h
          have := e h
          omega
      rw [hq] at v ⊢
      have bounds := fun i hi hi' => Move.join_bounds gl gr hm hl hr hw hz (i := i) hi hi'
      refine ⟨⟨v, ?_, ?_⟩, bounds⟩
      · intro hj
        simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at gp
        exact Nat.le_trans lo (bounds p.a.i (by omega) (by omega)).1
      · intro hj
        simp only [State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at gp
        have h := (bounds (p.m + 1 - p.b.i) (by omega) (by omega)).2
        rw [show p.m + 1 - (p.m + 1 - p.b.i) = p.b.i by omega] at h
        omega
    · intro w z _ _ hw hz
      rw [hq]
      exact Move.join_priv hm hl hr first last hw hz
  exact total.weaken (fun _ h => h) (fun _ _ h => h) hs

/-- A voluntary deduction pays for its target before the next query. -/
theorem State.voluntary (p : State) (a : Move) (valid : a.Holds)
    (check : a.check p p.s = true) : p.Holds :=
  (Move.score valid check).weaken (fun _ h => h.1) (fun _ _ h => h) le_rfl

/-- A lower rank bound propagates toward higher row indices. -/
theorem Move.low {a : Move} {p : State} {i j start : ℕ} (ha : a.Holds)
    (hc : a.check p (p.s - 1) = true)
    (hs : 1 ≤ start) (hi : start ≤ i) (hi' : i ≤ p.m) (hj : j ≤ a.floor p start) :
    Score p.m p.n (fun w => p.pub w ∧ j ≤ w i) p.priv (p.s - 1) := by
  apply (Move.score ha hc).weaken _ (fun _ _ h => h) le_rfl
  intro w hw
  exact ⟨hw.1, Nat.le_trans hj (Nat.le_trans (hw.2 start hs (Nat.le_trans hi hi')).1
    (hw.1.1.2 start i hs hi hi'))⟩

/-- An upper rank bound propagates toward lower row indices. -/
theorem Move.high {a : Move} {p : State} {i j stop : ℕ} (ha : a.Holds)
    (hc : a.check p (p.s - 1) = true)
    (hi : 1 ≤ i) (hi' : i ≤ stop) (he : stop ≤ p.m)
    (hj : p.n < j + a.rFloor p (p.m + 1 - stop)) :
    Score p.m p.n (fun w => p.pub w ∧ w i < j) p.priv (p.s - 1) := by
  apply (Move.score ha hc).weaken _ (fun _ _ h => h) le_rfl
  intro w hw
  have := (hw.2 stop (Nat.le_trans hi hi') he).2
  have := hw.1.1.2 i stop hi hi' he
  exact ⟨hw.1, by omega⟩

/-- A closed interval ending at stop, with replies for low and high columns. -/
structure Row where
  stop : ℕ
  lo : Move
  hi : Move

/-- The two column ranges must meet after including the public facts. -/
def Row.check (r : Row) (p : State) (start : ℕ) : Bool :=
  start ≤ r.stop && r.stop ≤ p.m &&
  r.lo.check p (p.s - 1) && r.hi.check p (p.s - 1) &&
  p.n ≤ max (r.lo.floor p start) (p.a.floor start) +
    max (r.hi.rFloor p (p.m + 1 - r.stop)) (p.b.floor (p.m + 1 - r.stop))

def Rows.Hold : List Row → Prop
  | [] => True
  | r :: rs => r.lo.Holds ∧ r.hi.Holds ∧ Rows.Hold rs

def Rows.check (p : State) (start : ℕ) : List Row → Bool
  | [] => p.m < start
  | r :: rs => r.check p start && Rows.check p (r.stop + 1) rs

def State.check (p : State) (rows : List Row) : Bool :=
  p.ambiguous && Rows.check p 1 rows

/-- Cover a fresh query using an interval of rows and a pair of replies. -/
theorem Row.answers {r : Row} {p : State} {start i j : ℕ}
    (lo : r.lo.Holds) (hi : r.hi.Holds) (hc : r.check p start = true)
    (gp : p.good = true) (hs : 1 ≤ start) (hsi : start ≤ i) (hie : i ≤ r.stop)
    (yes : ∃ u, p.pub u ∧ j ≤ u i) (no : ∃ v, p.pub v ∧ v i < j) :
    Score p.m p.n (fun w => p.pub w ∧ j ≤ w i) p.priv (p.s - 1) ∨
    Score p.m p.n (fun w => p.pub w ∧ w i < j) p.priv (p.s - 1) := by
  simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hse, he⟩, hl⟩, hh⟩, cover⟩ := hc
  by_cases hj : j ≤ r.lo.floor p start
  · exact .inl (Move.low lo hl hs hsi (Nat.le_trans hie he) hj)
  right
  apply Move.high hi hh (Nat.le_trans hs hsi) hie he
  obtain ⟨u, hu, hju⟩ := yes
  obtain ⟨v, hv, hvj⟩ := no
  have := State.floor_le hv gp (Nat.le_trans hse he)
  have := hv.1.2 start i hs hsi (Nat.le_trans hie he)
  have := State.rFloor_le hu gp (Nat.le_trans hs hse) he
  have := hu.1.2 i r.stop (Nat.le_trans hs hsi) hie he
  omega

private theorem Rows.answers {rs : List Row} {p : State} {start i j : ℕ}
    (v : Rows.Hold rs) (hc : Rows.check p start rs = true)
    (gp : p.good = true) (hs : 1 ≤ start) (hsi : start ≤ i) (him : i ≤ p.m)
    (yes : ∃ u, p.pub u ∧ j ≤ u i) (no : ∃ v, p.pub v ∧ v i < j) :
    Score p.m p.n (fun w => p.pub w ∧ j ≤ w i) p.priv (p.s - 1) ∨
    Score p.m p.n (fun w => p.pub w ∧ w i < j) p.priv (p.s - 1) := by
  induction rs generalizing start with
  | nil =>
    simp only [Rows.check, decide_eq_true_eq] at hc
    omega
  | cons r rs ih =>
    simp only [Rows.check, Bool.and_eq_true] at hc
    rw [Rows.Hold] at v
    by_cases hie : i ≤ r.stop
    · exact Row.answers v.1 v.2.1 hc.1 gp hs hsi hie yes no
    · exact ih v.2.2 hc.2 (by omega) (by omega)

/-- The row certificate supplies a response to every fresh query of the state. -/
theorem State.cert (p : State) (rows : List Row) (valid : Rows.Hold rows)
    (check : p.check rows = true) : p.Holds := by
  simp only [State.check, Bool.and_eq_true] at check
  apply Score.byAnswers (State.diff check.1)
  intro i j hi hi' _ _ yes no
  have gp := check.1
  simp only [State.ambiguous, Bool.and_eq_true] at gp
  exact Rows.answers valid check.2 gp.1.1.1 le_rfl hi hi' yes no

end TapeMerge
