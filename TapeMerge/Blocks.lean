module

public import TapeMerge.Band
public import TapeMerge.Rate

/-!
# Shared blocks for arbitrary savings budgets

A voluntary split at a shared B adds the deficits of its children. A block
of lengths 36 and 78 therefore removes 36 and 77 keys, reducing the excess
by 347 while spending eight units. The initial block depends on the residue
of the required deficit.
-/

@[expose] public section

namespace TapeMerge

/-- An unmarked merge with endpoint bits a and b and deficit d. -/
def Block (m n a b d : ℕ) : Prop :=
  (State.mk m n ⟨a, 0, 0⟩ ⟨b, 0, 0⟩ (m + n - 1 - d)).Holds

/-- Forget private endpoints to obtain the ordinary savings bound. -/
theorem Block.savings {m n a b d : ℕ} (h : Block m n a b d) :
    m + n - 1 - M m n ≤ d := by
  have h' : m + n - 1 - d ≤ M m n := by
    apply Score.le_M (D := fun _ => True)
    unfold Block State.Holds at h
    exact h.weaken (fun _ hw => hw.1) (fun _ _ _ => trivial) le_rfl
  omega

/-- The pivot is the last B of the initial block and the first B of the remainder. -/
theorem Block.join {x y u v a b d e : ℕ} (hl : Block x (y + 1) a 1 d)
    (hr : Block u v 1 b e) (hx : 1 ≤ x) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Block (x + u) (y + v) a b (d + e) := by
  unfold Block at *
  apply State.voluntary _ (.pair
    ⟨x, y + 1, ⟨a, 0, 0⟩, ⟨1, 0, 0⟩, x + (y + 1) - 1 - d⟩
    ⟨u, v, ⟨1, 0, 0⟩, ⟨b, 0, 0⟩, u + v - 1 - e⟩) ⟨hl, hr⟩
  simp only [Move.check, Move.left, Move.right, Move.shared, Move.first, Move.last,
    State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  simp only [Nat.zero_le, true_or, true_and, and_true]
  repeat' first | apply And.intro | apply decide_eq_true | omega
  · change a ≤ if x = 0 then y + v - v + 1 else a
    rw [ite_eq_right (show x ≠ 0 by omega)]
  · change b ≤ if u = 0 then y + v - (y + 1) + 1 else b
    rw [ite_eq_right (show u ≠ 0 by omega)]

private theorem copies {u v d : ℕ} (step8 : Block 36 78 1 1 8)
    (tail : Block u v 1 0 d) (hu : 1 ≤ u) (hv : 1 ≤ v) (k : ℕ) :
    Block (36 * k + u) (77 * k + v) 1 0 (8 * k + d) := by
  induction k with
  | zero => simpa using tail
  | succ k ih =>
    have h := Block.join (y := 77) step8 ih (by decide) (by omega) (by omega)
    rwa [show 36 * (k + 1) + u = 36 + (36 * k + u) by omega,
      show 77 * (k + 1) + v = 77 + (77 * k + v) by omega,
      show 8 * (k + 1) + d = 8 + (8 * k + d) by omega]

/-- **Proposition 12** (`extra`). From the unmarked rows, the shared blocks
and terminal bounds, obtain the savings estimate for all first lengths at least 26. -/
theorem savings347
    (free : ∀ m n d : ℕ, 26 ≤ m → m + 1 ≤ n → d ≤ 7 →
      19 * n ≤ 31 * m + 11 + 347 * d / 8 → Block m n 0 0 d)
    (tail : ∀ m n d : ℕ, 1 ≤ m → m + 1 ≤ n → 1 ≤ d → d ≤ 7 →
      36 * n ≤ 77 * m + 5 → 19 * n ≤ 31 * m + 4 + 347 * d / 8 → Block m n 1 0 d)
    (tail2 : ∀ m n : ℕ, 1 ≤ m → m + 1 ≤ n → 36 * n ≤ 77 * m + 42 →
      19 * n ≤ 31 * m + 91 → Block m n 1 0 2)
    (start6 : Block 30 64 0 1 6) (start8 : Block 37 80 0 1 8)
    (step8 : Block 36 78 1 1 8) (m n : ℕ) (hm : 26 ≤ m) (hn : m ≤ n)
    (hu : 36 * n ≤ 77 * m) :
    m + n - 1 - M m n ≤ (8 * (19 * n - (31 * m + (if m < 16 then 5 else 11))) + 346) / 347 := by
  rw [ite_eq_right (show ¬m < 16 by omega)]
  by_cases he : m = n
  · subst n
    rw [(alternating m m (by omega) le_rfl (by omega)).eq_M]
    omega
  let d := (8 * (19 * n - (31 * m + 11)) + 346) / 347
  by_cases hd : d ≤ 7
  · exact (free m n d hm (by omega) hd (by omega)).savings
  let k := d / 8 - 1
  let r := d % 8
  have h₁ : 8 * (31 * m + 11) + 347 * (8 * k + 7 + r) < 8 * (19 * n) := by omega
  have h₂ : 8 * (19 * n) ≤ 8 * (31 * m + 11) + 347 * (8 * k + 8 + r) := by omega
  have hd' : d = 8 * k + 8 + r := by omega
  by_cases hr : r = 0
  · let u := m - (30 + 36 * k)
    let v := n - (63 + 77 * k)
    have hM : 1 ≤ u := by omega
    have hN : u + 1 ≤ v := by omega
    have ht := tail2 u v hM hN (by omega) (by omega)
    have h := Block.join (y := 63) start6 (copies step8 ht hM (by omega) k)
      (by decide) (by omega) (by omega)
    rw [show 30 + (36 * k + u) = m by omega, show 63 + (77 * k + v) = n by omega,
      show 6 + (8 * k + 2) = d by omega] at h
    exact h.savings
  · let u := m - (37 + 36 * k)
    let v := n - (79 + 77 * k)
    have hM : 1 ≤ u := by omega
    have hN : u + 1 ≤ v := by omega
    have ht := tail u v r hM hN (by omega) (by omega) (by omega) (by omega)
    have h := Block.join (y := 79) start8 (copies step8 ht hM (by omega) k)
      (by decide) (by omega) (by omega)
    rw [show 37 + (36 * k + u) = m by omega, show 79 + (77 * k + v) = n by omega,
      show 8 + (8 * k + r) = d by omega] at h
    exact h.savings

end TapeMerge
