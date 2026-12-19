module

public import TapeMerge.Apply

/-!
# Endpoint estimates and row coverage at slope 8/5

The unmarked affine bands give the estimates at large sizes. Shorter lengths
use windows whose deficits depend on which endpoint caps reach the cell.
The crossing replies use a shared B and place the extra unit of deficit on
the side with one fewer A.
-/

@[expose] public section

namespace TapeMerge

/-- Symbols for a free end, a prescribed B, and a prescribed B with unit deficit. -/
inductive EndSymbol
  | F | B | C
deriving DecidableEq, Repr

namespace EndSymbol

def bit : EndSymbol → ℕ
  | F => 0
  | B | C => 1

def cost : EndSymbol → ℕ
  | F | B => 0
  | C => 1

def offset : EndSymbol → ℤ
  | F => 0
  | B => -3
  | C => 10

def cap (a b : EndSymbol) (m : ℕ) : ℕ :=
  (8 * (m : ℤ) + 2 + a.offset + b.offset).toNat / 5 -
    (if (a = B ∧ b = B ∧ m = 5) ∨ (a = C ∧ b = C ∧ (m = 1 ∨ m = 3)) then 1 else 0)

def state (a b : EndSymbol) (m n : ℕ) : State :=
  ⟨m, n, ⟨a.bit, 0, 0⟩, ⟨b.bit, 0, 0⟩, m + n - 1 - (a.cost + b.cost)⟩

end EndSymbol

open EndSymbol

def EndpointBounds : Prop :=
  ∀ a b : EndSymbol, ∀ m n : ℕ, 1 ≤ m → m + a.bit * b.bit ≤ n → n ≤ a.cap b m →
    Block m n a.bit b.bit (a.cost + b.cost)

def elementOne : Window :=
  ⟨fun m => m + 1, fun m => (8*m + 12)/5 + 1,
   fun m n => ⟨m, n, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩,
    m + n - 1 - (if 5*n + 1 ≤ 8*m then 0 else 1)⟩⟩

def elementBoth : Window :=
  ⟨fun m => m + 1, fun m => ((8*m + 22)/5 - (if m = 1 ∨ m = 3 then 1 else 0)) + 1,
   fun m n => ⟨m, n, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩,
    m + n - 1 - (if n ≤ (8*m - 4)/5 - (if m = 5 then 1 else 0) then 0
                  else if 5*n ≤ 8*m+9 ∨ m = 1 ∧ n = 4 then 1 else 2)⟩⟩

theorem oneFour (both : elementBoth.All 1 26) : Block 1 4 1 1 1 :=
  both 1 (by decide) (by decide) 4 (by decide) (by decide)

private theorem diagonalBlock (a b : EndSymbol) {m : ℕ} (h : m + a.bit * b.bit ≤ m) :
    Block m m a.bit b.bit (a.cost + b.cost) := by
  unfold Block
  apply State.alt _ b.bit
  cases a <;> cases b <;> simp [State.altCheck, State.good, bit] at h ⊢ <;> omega

private theorem largeBlock (big : Large) (a b : EndSymbol) {m n : ℕ} (hm : 26 ≤ m)
    (hn : m + 1 ≤ n) (hu : n ≤ a.cap b m) : Block m n a.bit b.bit (a.cost + b.cost) := by
  have hw : 19 * (2 + a.offset + b.offset) ≤
      5 * weight a.bit b.bit (a.cost + b.cost) := by cases a <;> cases b <;> decide
  apply big a.bit b.bit (a.cost + b.cost) (by cases a <;> decide) (by cases b <;> decide)
    (by cases a <;> cases b <;> decide) m n
  refine ⟨hm, hn, ?_⟩
  dsimp [plainBand]
  unfold cap at hu
  omega

private theorem shortFree (free : freeWindow.All 1 26) {m n : ℕ} (hm : 1 ≤ m)
    (hs : m < 26) (hn : m + 1 ≤ n) (hu : n ≤ F.cap F m) : Block m n 0 0 0 := by
  simp [cap, offset] at hu
  have h : Block m n 0 0 (freeBudget m n) :=
    free m hm hs n (by dsimp [freeWindow]; omega) (by dsimp [freeWindow]; omega)
  have he : n ≤ L19 m := by unfold L19; split_ifs <;> omega
  rwa [freeBudget, ite_eq_left he] at h

private theorem shortOne (one : elementOne.All 1 26) {m n : ℕ} (hm : 1 ≤ m)
    (hs : m < 26) (hn : m + 1 ≤ n) (a : EndSymbol) (ha : a.bit = 1)
    (hu : n ≤ a.cap F m) : Block m n a.bit 0 (a.cost + 0) := by
  have h : Block m n 1 0 (if 5*n + 1 ≤ 8*m then 0 else 1) := by
    apply one m hm hs n hn
    dsimp [elementOne]
    cases a <;> simp [cap, bit, offset] at ha hu <;> omega
  rw [ha]
  apply h.relax
  cases a <;> simp [cap, bit, offset, EndSymbol.cost] at ha hu ⊢ <;> split_ifs at * <;> omega

private theorem shortBoth (both : elementBoth.All 1 26) {m n : ℕ} (hm : 1 ≤ m)
    (hs : m < 26) (hn : m + 1 ≤ n) (a b : EndSymbol) (ha : a.bit = 1) (hb : b.bit = 1)
    (hu : n ≤ a.cap b m) : Block m n a.bit b.bit (a.cost + b.cost) := by
  have h : Block m n 1 1
      (if n ≤ (8*m - 4)/5 - (if m = 5 then 1 else 0) then 0
       else if 5*n ≤ 8*m+9 ∨ m = 1 ∧ n = 4 then 1 else 2) := by
    apply both m hm hs n hn
    dsimp [elementBoth]
    cases a <;> cases b <;> simp [cap, bit, offset] at ha hb hu <;> split_ifs at * <;> omega
  rw [ha, hb]
  apply h.relax
  cases a <;> cases b <;> simp [cap, bit, offset, EndSymbol.cost] at ha hb hu ⊢ <;>
    split_ifs at * <;> omega

private theorem cap_comm (a b : EndSymbol) (m : ℕ) : a.cap b m = b.cap a m := by
  unfold cap
  rw [add_right_comm (8 * (m : ℤ) + 2)]
  cases a <;> cases b <;> simp

/-- **Lemma 5** (`bounds`). The endpoint estimates include the corrected caps. -/
theorem endpointBounds (big : Large) (free : freeWindow.All 1 26)
    (one : elementOne.All 1 26) (both : elementBoth.All 1 26) : EndpointBounds := by
  intro a b m n hm hn hu
  by_cases he : m = n
  · subst n
    exact diagonalBlock a b hn
  have hn' : m + 1 ≤ n := by omega
  by_cases hs : m < 26
  · by_cases hb : b = F
    · subst b
      by_cases ha : a = F
      · subst a
        exact shortFree free hm hs hn' hu
      exact shortOne one hm hs hn' a (by cases a <;> simp_all [bit]) hu
    have hb' : b.bit = 1 := by cases b <;> simp_all [bit]
    by_cases ha : a = F
    · subst a
      rw [cap_comm] at hu
      rw [Nat.add_comm F.cost]
      exact State.Holds.flip (shortOne one hm hs hn' b hb' hu) (by rfl)
    exact shortBoth both hm hs hn' a b (by cases a <;> simp_all [bit]) hb' hu
  exact largeBlock big a b (by omega) hn' hu

namespace EndSymbol

def r (a : EndSymbol) (i : ℕ) : ℕ := i + a.bit

def G (a : EndSymbol) (i : ℕ) : ℕ :=
  max (a.r i) ((8 * (i : ℤ) + a.offset - 1).toNat / 5)

/-- Available cap for aB at first length i. -/
def P (a : EndSymbol) (i : ℕ) : ℕ := a.G i - (if a = B ∧ i = 5 then 1 else 0)

/-- Available cap for aC at first length i−1, less the shared key. -/
def Q (a : EndSymbol) (i : ℕ) : ℕ := a.G i - (if a = C ∧ (i = 2 ∨ i = 4) then 1 else 0)

private theorem minCap (a : EndSymbol) {i : ℕ} (hi : 2 ≤ i) :
    a.r i ≤ a.P i ∧ a.r i ≤ a.Q i := by
  cases a <;> simp [P, Q, G, r, bit, offset] <;> split_ifs <;> omega

private theorem pieceP (bound : EndpointBounds) (a : EndSymbol) {i y : ℕ}
    (hi : 2 ≤ i) (hl : a.r i ≤ y) (hu : y ≤ a.P i) : (a.state B i y).Holds := by
  by_cases h : y ≤ a.cap B i
  · exact bound a B i y (by omega) (by simpa [bit, r] using hl) h
  have h' : a = B ∧ i = 2 ∧ y = 3 := by
    cases a <;> simp [P, G, r, cap, bit, offset] at h hl hu ⊢ <;> (try split_ifs at *) <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := h'
  exact State.alt _ 0 rfl

private theorem pieceQ (bound : EndpointBounds) (extra : Block 1 4 1 1 1)
    (a : EndSymbol) {i z : ℕ} (hi : 2 ≤ i) (hl : a.r i ≤ z) (hu : z ≤ a.Q i) :
    (a.state C (i-1) (z+1)).Holds := by
  by_cases h : z + 1 ≤ a.cap C (i-1)
  · apply bound a C (i-1) (z+1) (by omega) _ h
    simp only [r] at hl
    simp only [show C.bit = 1 from rfl, Nat.mul_one]
    omega
  have h' : a = B ∧ i = 2 ∧ z = 3 := by
    cases a <;> simp [Q, G, r, cap, bit, offset] at h hl hu ⊢ <;> (try split_ifs at *) <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := h'
  exact extra

private theorem reverseState {a b : EndSymbol} {m n : ℕ} (h : (a.state b m n).Holds) :
    (b.state a m n).Holds := by
  unfold state
  rw [Nat.add_comm b.cost]
  exact h.flip rfl

private def pivot (a b l t : EndSymbol) (x y u v : ℕ) : Move :=
  .pair (a.state l x y) (t.state b u v)

private theorem pivotCheck {a b l t : EndSymbol} {x y u v m n : ℕ}
    (hl : l.bit = 1) (ht : t.bit = 1) (hd : l.cost + t.cost = 1)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hm : x + u = m) (hn : y + v = n + 1) :
    (pivot a b l t x y u v).check (a.state b m n) ((a.state b m n).s - 1) = true := by
  simp only [Move.check, Move.first, Move.last, Move.shared, pivot, Move.left, Move.right,
    state, State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Nat.zero_le, true_or, true_and, and_true]
  repeat' first | apply And.intro | apply decide_eq_true | omega
  · change a.bit ≤ if x = 0 then n - v + t.bit else a.bit
    rw [ite_eq_right (show x ≠ 0 by omega)]
  · change b.bit ≤ if u = 0 then n - y + l.bit else b.bit
    rw [ite_eq_right (show u ≠ 0 by omega)]

end EndSymbol

/-- **Lemma 6** (`row`). In the range (3.3), the cap test (3.5) gives a
crossing answer for every column j. The reflected row index is k. -/
theorem rowCoverage (bound : EndpointBounds) (extra : Block 1 4 1 1 1)
    (a b : EndSymbol) (m n i k j : ℕ)
    (hrow : i + k = m + 1) (hi : 2 ≤ i) (hk : 2 ≤ k)
    (hl : max (m + 2) (m + 1 + a.bit + b.bit) ≤ n)
    (hu : n ≤ min (a.P i + b.Q k) (min (a.Q i + b.P k) (a.Q i + b.Q k))) :
    (a.state b m n).answers i j := by
  let y := max (a.r i) (n - b.Q k)
  let z := max (b.r k) (n - a.Q i)
  obtain ⟨hP, hQ⟩ := a.minCap hi
  obtain ⟨hP', hQ'⟩ := b.minCap hk
  have room : a.r i + b.r k ≤ n := by unfold r; omega
  have hy : a.r i ≤ y := le_max_left _ _
  have hz : b.r k ≤ z := le_max_left _ _
  have hyz : y + z ≤ n := by omega
  have hy' : 1 ≤ y := by unfold r at hy; omega
  have hz' : 1 ≤ z := by unfold r at hz; omega
  by_cases hj : y < j
  · right
    have valid : (pivot a b B C i y (k-1) (n-y+1)).Holds :=
      ⟨a.pieceP bound hi hy (by omega),
        reverseState (b.pieceQ bound extra hk (by omega) (by omega))⟩
    apply Move.high (p := a.state b m n) (stop := i) valid
      (pivotCheck rfl rfl rfl (by omega) hy' (by omega) (by omega) (by omega) (by omega))
      (by omega) le_rfl (by dsimp [state]; omega)
    unfold Move.rFloor
    rw [ite_eq_right (show ¬(a.state b m n).m + 1 - i ≤
        (pivot a b B C i y (k-1) (n-y+1)).right.m by
      dsimp [pivot, Move.right, state]
      omega)]
    dsimp [pivot, Move.left, Move.right, state]
    omega
  · left
    have valid : (pivot a b C B (i-1) (n-z+1) k z).Holds :=
      ⟨a.pieceQ bound extra hi (by omega) (by omega),
        reverseState (b.pieceP bound hk hz (by omega))⟩
    apply Move.low (p := a.state b m n) (start := i) valid
      (pivotCheck rfl rfl rfl (by omega) (by omega) (by omega) hz' (by omega) (by omega))
      (by omega) le_rfl (by dsimp [state]; omega)
    unfold Move.floor
    rw [ite_eq_right (show ¬i ≤ (pivot a b C B (i-1) (n-z+1) k z).left.m by
      dsimp [pivot, Move.left, state]
      omega)]
    dsimp [pivot, Move.left, Move.right, state]
    omega

end TapeMerge
