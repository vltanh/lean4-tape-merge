module

public import TapeMerge.Blocks
public import TapeMerge.Consequences
public import TapeMerge.Grid
import Mathlib.Tactic.IntervalCases

/-!
# From affine bands to comparison bounds

The unmarked bands supply the all-size induction beyond the finite window.
Shorter inputs have separate demands for the free problem and the terminal
problem with a private first B. The latter is the remainder of a chain
of shared blocks.
-/

@[expose] public section

namespace TapeMerge

/-- Appendix C weights indexed by the number of prescribed ends and the deficit. -/
def weight (a b d : ℕ) : ℤ :=
  let row : List ℤ := match a + b with
    | 0 => [11, 64, 116, 163, 207, 249, 287, 318]
    | 1 => [-2, 52, 104, 152, 197, 242, 280, 307]
    | _ => [-14, 40, 92, 142, 187, 232, 276, 299]
  row.getD d 0

def plainBand (a b d : ℕ) : Band :=
  ⟨⟨a, 0, 0⟩, ⟨b, 0, 0⟩, d, weight a b d, 1⟩

/-- The unmarked affine bands for unequal lengths. -/
def Large : Prop :=
  ∀ a b d : ℕ, a ≤ 1 → b ≤ 1 → d ≤ 7 →
    ∀ m n, (plainBand a b d).fits m n → ((plainBand a b d).atSize m n).Holds

def freeBudget (m n : ℕ) : ℕ :=
  if n ≤ L19 m then 0 else
    (8 * (19 * n - (31 * m + (if m < 16 then 5 else 11))) + 346) / 347

/-- Demand full comparison cost through the endpoint and the ceiling bound beyond it. -/
def freeWindow : Window :=
  ⟨fun m => m, fun m => 77 * m / 36 + 1,
    fun m n => ⟨m, n, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, m + n - 1 - freeBudget m n⟩⟩

/-- The smaller of the applicable terminal budgets. The enlarged outer range
for deficit two is needed at residue zero. -/
def tailBudget (m n : ℕ) : ℕ :=
  if 36 * n ≤ 77 * m + 5 ∧ 19 * n ≤ 31 * m + 47 then 1
  else if 19 * n ≤ 31 * m + 91 then 2
  else (8 * (19 * n - (31 * m + 4)) + 346) / 347

def tailWindow : Window :=
  ⟨fun m => m + 1, fun m => max ((77 * m + 5) / 36)
    (min ((77 * m + 42) / 36) ((31 * m + 91) / 19)) + 1,
    fun m n => ⟨m, n, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩, m + n - 1 - tailBudget m n⟩⟩

theorem Block.relax {m n a b d e : ℕ} (h : Block m n a b d) (he : d ≤ e) :
    Block m n a b e := by
  unfold Block State.Holds at h ⊢
  exact h.weaken (fun _ hw => hw) (fun _ _ hw => hw) (by dsimp; omega)

theorem Block.optimum {m n a b : ℕ} (h : Block m n a b 0) :
    Optimum m n (m + n - 1) := by
  have hs := h.savings
  rw [← show M m n = m + n - 1 from le_antisymm (M_le_tape m n) (by omega)]
  exact M_optimum m n

private theorem free_large (big : Large) (m n d : ℕ) (hm : 26 ≤ m)
    (hn : m + 1 ≤ n) (hd : d ≤ 7) (he : 19 * n ≤ 31 * m + 11 + 347 * d / 8) :
    Block m n 0 0 d := by
  have hw : (11 + 347 * d / 8 : ℕ) ≤ weight 0 0 d := by interval_cases d <;> decide
  apply big 0 0 d (by decide) (by decide) hd m n
  exact ⟨hm, hn, by dsimp [plainBand]; omega⟩

private theorem tail_large (big : Large) (m n d : ℕ) (hm : 26 ≤ m)
    (hn : m + 1 ≤ n) (hd : 1 ≤ d) (hd' : d ≤ 7)
    (he : 19 * n ≤ 31 * m + 4 + 347 * d / 8) : Block m n 1 0 d := by
  have hw : (4 + 347 * d / 8 : ℕ) ≤ weight 1 0 d := by interval_cases d <;> decide
  apply big 1 0 d (by decide) (by decide) hd' m n
  exact ⟨hm, hn, by dsimp [plainBand]; omega⟩

private theorem free_small (free : freeWindow.All 1 26) (m n : ℕ) (hm : 1 ≤ m)
    (hs : m < 26) (hn : m ≤ n) (hu : 36 * n ≤ 77 * m) :
    Block m n 0 0 (freeBudget m n) :=
  free m hm hs n hn (by dsimp [freeWindow]; omega)

private theorem tail_all (big : Large) (tail : tailWindow.All 1 26)
    (m n d : ℕ) (hm : 1 ≤ m) (hn : m + 1 ≤ n) (hd : 1 ≤ d) (hd' : d ≤ 7)
    (hu : 36 * n ≤ 77 * m + 5) (he : 19 * n ≤ 31 * m + 4 + 347 * d / 8) :
    Block m n 1 0 d := by
  by_cases hs : m < 26
  · have h : Block m n 1 0 (tailBudget m n) :=
      tail m hm hs n hn (by dsimp [tailWindow]; omega)
    apply h.relax
    unfold tailBudget
    split_ifs <;> omega
  exact tail_large big m n d (by omega) hn hd hd' he

private theorem tail_two (big : Large) (tail : tailWindow.All 1 26)
    (m n : ℕ) (hm : 1 ≤ m) (hn : m + 1 ≤ n)
    (hu : 36 * n ≤ 77 * m + 42) (he : 19 * n ≤ 31 * m + 91) : Block m n 1 0 2 := by
  by_cases hs : m < 26
  · have h : Block m n 1 0 (tailBudget m n) :=
      tail m hm hs n hn (by dsimp [tailWindow]; omega)
    apply h.relax
    unfold tailBudget
    split_ifs <;> omega
  apply big 1 0 2 (by decide) (by decide) (by decide) m n
  refine ⟨by omega, hn, ?_⟩
  change 19 * (n : ℤ) ≤ 31 * (m : ℤ) + 104
  omega

/-- Appendix C, sufficient endpoint with denominator nineteen. -/
theorem endpoint19 (big : Large) (free : freeWindow.All 1 26)
    (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (he : n ≤ L19 m) :
    Optimum m n (m + n - 1) := by
  by_cases hs : m < 26
  · have hu : 36 * n ≤ 77 * m := by
      unfold L19 at he
      split_ifs at he <;> omega
    have h := free_small free m n hm hs hn hu
    rw [freeBudget, ite_eq_left he] at h
    exact h.optimum
  by_cases h : m = n
  · exact alternating m n hm hn (by omega)
  apply (free_large big m n 0 (by omega) (by omega) (by decide) _).optimum
  unfold L19 at he
  split_ifs at he <;> omega

/-- Appendix C, savings bound over the full range of positive lengths. -/
theorem extra347 (big : Large) (free : freeWindow.All 1 26) (tail : tailWindow.All 1 26)
    (start6 : Block 30 64 0 1 6) (start8 : Block 37 80 0 1 8) (step8 : Block 36 78 1 1 8)
    (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (hu : 36 * n ≤ 77 * m) :
    m + n - 1 - M m n ≤ (8 * (19 * n - (31 * m + (if m < 16 then 5 else 11))) + 346) / 347 := by
  by_cases hs : m < 26
  · apply (free_small free m n hm hs hn hu).savings.trans
    unfold freeBudget
    split <;> omega
  exact savings347 (free_large big) (tail_all big tail) (tail_two big tail)
    start6 start8 step8 m n (by omega) hn hu

end TapeMerge
