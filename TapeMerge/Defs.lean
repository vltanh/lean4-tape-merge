module

public import Mathlib.Data.Nat.Basic

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace TapeMerge

/-- The entry at position i counts the B keys below Aᵢ. Positions start at one. -/
abbrev Word := ℕ → ℕ

/-- Every weakly increasing rank sequence in the rectangle gives a merge. -/
def Valid (m n : ℕ) (w : Word) : Prop :=
  (∀ i, 1 ≤ i → i ≤ m → w i ≤ n) ∧
  (∀ i j, 1 ≤ i → i ≤ j → j ≤ m → w i ≤ w j)

/-- A query asks whether Bⱼ precedes Aᵢ. Its children correspond to yes and no. -/
inductive Tree where
  | leaf
  | ask (i j : ℕ) (yes no : Tree)

/-- A tree solves the public problem if each reached leaf identifies the merge. -/
def Solves (m n : ℕ) (P : Word → Prop) : Tree → Prop
  | .leaf => ∀ u v, P u → P v → ∀ i, 1 ≤ i → i ≤ m → u i = v i
  | .ask i j l r => 1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ n ∧
      Solves m n (fun w => P w ∧ j ≤ w i) l ∧ Solves m n (fun w => P w ∧ w i < j) r

/-- Path length for a given input. -/
def cost (w : Word) : Tree → ℕ
  | .leaf => 0
  | .ask i j l r => (if j ≤ w i then cost w l else cost w r) + 1

/-- A lower bound with public input set P and private requirement D. -/
def Score (m n : ℕ) (P D : Word → Prop) (s : ℕ) : Prop :=
  ∀ t, Solves m n P t → ∃ w, P w ∧ D w ∧ s ≤ cost w t

/-- There exists a deterministic tree meeting the worst-case budget. -/
def CanMerge (m n k : ℕ) : Prop :=
  ∃ t, Solves m n (Valid m n) t ∧ ∀ w, Valid m n w → cost w t ≤ k

/-- The exact minimum worst-case comparison count is k. -/
def Optimum (m n k : ℕ) : Prop :=
  CanMerge m n k ∧ ∀ b, CanMerge m n b → k ≤ b

/-- The largest length at which the tape bound is attained. -/
def Alpha (m a : ℕ) : Prop :=
  m ≤ a ∧ Optimum m a (m + a - 1) ∧
    ∀ n, m ≤ n → Optimum m n (m + n - 1) → n ≤ a

end TapeMerge
-- END SHARED DEFINITIONS
