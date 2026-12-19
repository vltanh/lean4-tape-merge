module

public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.RingTheory.Coprime.Basic

/-!
# The worst-case optimality of tape merge beyond the golden ratio

An interleaving of two increasing lists of distinct keys is determined by
the number of B keys preceding each A key. Only the ranks from 1 through m
matter. Conversely, inserting A keys at their specified ranks, preserving
their internal order, realizes any valid word. The algorithm knows both
internal orders, so comparisons within a list convey no information.

M is the minimum worst-case number of adaptive comparisons. The affine
lower bound rules out the deterministic asymptotic prediction in Li, Sun
and Zhang, ISAAC 2016, pp. 51:2–51:3. A first saving at a finite ratio,
the last equality at each length and the onset of savings of positive
density are different questions. The statements distinguish these by the
infimum rho0, the predicate Alpha and the limiting rate mu.
-/

@[expose] public section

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


/-- Appendix C, the sufficient endpoint at slope 31/19. -/
def L19 (m : ℕ) : ℕ :=
  (31*m+11)/19 - (if m = 7 ∨ m = 9 ∨ m = 12 ∨ m = 15 then 1 else 0) +
    (if m = 2 ∨ m = 18 ∨ m = 21 then 1 else 0)

/-- Appendix C, the sufficient endpoint at slope 13/8. -/
def L8 (m : ℕ) : ℕ :=
  (13*m+6)/8 - (if m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 12 ∨ m = 15 then 1 else 0)


/-- The minimum worst-case cost over comparison trees solving the merge. -/
noncomputable def M (m n : ℕ) : ℕ := sInf {k | CanMerge m n k}

/-- The rate is the supremum of normalized block costs fitting the given slope. -/
noncomputable def mu (r : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ p q : ℕ, ∃ c : ℝ, 0 ≤ c ∧ c * p ≤ 1 ∧ c * q ≤ r ∧ x = c * M p q}

/-- Right endpoint of the slopes for which tape merge attains the asymptotic rate. -/
noncomputable def lambda : ℝ := sSup {r | 1 ≤ r ∧ mu r = 1 + r}

/-- Infimum over ratios admitting a saving at a finite size. -/
noncomputable def rho0 : ℝ :=
  sInf {r : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ m ≤ n ∧ M m n < m + n - 1 ∧ r = (n : ℝ) / m}

end TapeMerge

open Filter Topology Set
namespace TapeMerge.Palomar

/-- Theorem 1. The all-size comparison threshold. -/
theorem affine (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 19 * n ≤ 31 * m + 5) :
    Optimum m n (m + n - 1) :=
  by sorry

/-- Theorem 1. The larger intercept from length fifteen. -/
theorem affine_large (m n : ℕ) (hm : 15 ≤ m) (hn : m ≤ n)
    (h : 19 * n ≤ 31 * m + 8) : Optimum m n (m + n - 1) :=
  by sorry

/-- The last optimal length exists for every positive first length. -/
theorem last_exists (m : ℕ) (hm : 1 ≤ m) : ∃ a, Alpha m a :=
  by sorry

/-- Corollary 2. The deterministic threshold cannot approach the golden ratio. -/
theorem golden (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ m → Alpha m (a m)) :
    (1 + Real.sqrt 5) / 2 < 13 / 8 ∧ (13 : ℝ) / 8 < 31 / 19 ∧
    (31 : ℝ) / 19 ≤ liminf (fun m => (a m : ℝ) / m) atTop ∧
    ¬ Tendsto (fun m => (a m : ℝ) / m) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) :=
  by sorry

/-- Theorem 3. Optimality through the elementary affine range. -/
theorem elementary (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 5 * n ≤ 8 * m + 2) :
    Optimum m n (m + n - 1) :=
  by sorry

/-- The first extra integer has one exception. -/
theorem one_extra (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 5 * n ≤ 8 * m + 3)
    (he : (m, n) ≠ (9, 15)) : Optimum m n (m + n - 1) :=
  by sorry

/-- A depth-22 tree attains the lower bound at the exceptional pair. -/
theorem exception : M 9 15 = 22 :=
  by sorry

/-- Theorem 8. The ratio 13/8 exceeds the golden ratio. -/
theorem crossing (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 8 * n ≤ 13 * m) :
    Optimum m n (m + n - 1) :=
  by sorry

/-- Theorem 8. Affine version for large first lengths. -/
theorem crossing_large (m n : ℕ) (hm : 15 ≤ m) (hn : m ≤ n)
    (h : 8 * n ≤ 13 * m + 4) : Optimum m n (m + n - 1) :=
  by sorry

/-- Residue corrections for the sufficient endpoint at slope 13/8. -/
theorem endpoint_eight (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : n ≤ L8 m) :
    Optimum m n (m + n - 1) :=
  by sorry

/-- Sufficient endpoint at slope 31/19 with small-length corrections. -/
theorem endpoint_nineteen (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : n ≤ L19 m) :
    Optimum m n (m+n-1) :=
  by sorry

/-- Corollary 7. The residue-sensitive bound through ratio 13/6. -/
theorem elementary_savings (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n)
    (hu : 6 * n ≤ 13 * m) (he : 8 * m + 2 < 5 * n) :
    m + n - 1 - M m n ≤
      2 * ((5 * n - 8 * m) / 17) + 1 + (if 13 ≤ (5 * n - 8 * m) % 17 then 1 else 0) :=
  by sorry

/-- Proposition 9. The block bound through ratio 25/12. -/
theorem linear_savings (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n)
    (hu : 12 * n ≤ 25 * m) (he : 31 * m < 19 * n) :
    m + n - 1 - M m n ≤ 5 * ((19 * n - 31 * m) / 206) + 5 :=
  by sorry

/-- Proposition 12. The ceiling bound through ratio 77/36. -/
theorem certificate_savings (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (hu : 36*n ≤ 77*m) :
    m+n-1-M m n ≤ (8*(19*n-(31*m+(if m < 16 then 5 else 11)))+346)/347 :=
  by sorry

/-- The outer ray of the savings bound. -/
theorem outer (t : ℕ) (ht : 1 ≤ t) :
    105 * t - 1 ≤ M (36 * t) (77 * t) :=
  by sorry

/-- Bounds when the longer list has twice as many keys. -/
theorem twice (m : ℕ) (hm : 1 ≤ m) :
    (47 * m + 16) / 17 ≤ M m (2 * m) + 2 ∧
    (583 * m + 205) / 206 ≤ M m (2 * m) + 6 ∧
    985 / 347 ≤ mu 2 :=
  by sorry

/-- Counting possible interleavings gives a depth lower bound. -/
theorem counting (m n : ℕ) : Nat.clog 2 ((m + n).choose m) ≤ M m n :=
  by sorry

/-- The gap above the real logarithm grows at least linearly. -/
theorem gap (m n : ℕ) (hm : 1 ≤ m) (hl : 8*m ≤ 5*n) (hu : n ≤ 2*m) :
    0 < 47 / 17 - Real.logb 2 (27 / 4) ∧
    (47 / 17 - Real.logb 2 (27 / 4)) * m - 2 ≤
      (M m n : ℝ) - Real.logb 2 ((m + n).choose m) :=
  by sorry

/-- Proposition 10. A joint limit along any approach to the specified ratio. -/
theorem limit {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {r : ℝ}
    (hr : 1 ≤ r) (hm : Tendsto m l atTop)
    (hn : Tendsto (fun i => (n i : ℝ) / m i) l (𝓝 r)) :
    Tendsto (fun i => (M (m i) (n i) : ℝ) / m i) l (𝓝 (mu r)) :=
  by sorry

/-- Proposition 10. The equality set of the limiting rate is a closed interval. -/
theorem shape : ContinuousOn mu (Ici 1) ∧ MonotoneOn mu (Ici 1) ∧
    ConcaveOn ℝ (Ici 1) mu ∧ {r | 1 ≤ r ∧ mu r = 1 + r} = Icc 1 lambda :=
  by sorry

/-- Bounds on the infimum of ratios admitting any strict saving. -/
theorem first_saving : 31 / 19 ≤ rho0 ∧ rho0 ≤ 5 / 3 :=
  by sorry

/-- The last equality and the onset of linear savings. -/
theorem threshold_chain (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ m → Alpha m (a m)) :
    rho0 ≤ liminf (fun m => (a m : ℝ) / m) atTop ∧
    liminf (fun m => (a m : ℝ) / m) atTop ≤ limsup (fun m => (a m : ℝ) / m) atTop ∧
    limsup (fun m => (a m : ℝ) / m) atTop ≤ lambda ∧ lambda ≤ 2 :=
  by sorry

/-- Lemma 11. The exact span criterion for adjacent shared cuts. -/
theorem rounding {P Q L U : ℤ} {S : Set (ℤ × ℤ)}
    (hp : 0 < P) (_hq : 0 < Q) (cop : IsCoprime Q P)
    (wide : ∀ ab ∈ S, P - 1 ≤ ab.2 - ab.1)
    (hmin : IsLeast (Prod.fst '' S) L) (hmax : IsGreatest (Prod.snd '' S) U) :
    (∀ i : ℤ, 1 ≤ i → ∃ y Y : ℤ,
      (∃ ab ∈ S, ab.1 ≤ P * y - Q * i ∧ P * y - Q * i ≤ ab.2) ∧
      (∃ ab ∈ S, ab.1 ≤ P * Y - Q * (i - 1) ∧ P * Y - Q * (i - 1) ≤ ab.2) ∧
      ∀ j : ℤ, y < j ∨ j < Y) ↔ Q + 2 * P - 1 ≤ U - L :=
  by sorry

/-- The final merge for the indicated run lengths. -/
theorem last_merge (p N : ℕ) (hp : 16 ≤ p) (hl : 2 * p ≤ N)
    (hu : N ≤ p + (31 * p + 8) / 19) : Optimum p (N - p) (N - 1) :=
  by sorry

/-- Exact values on the comparison rays and the final-merge examples. -/
theorem examples :
    M 95 155 = 249 ∧ M 100 160 = 259 ∧ M 128 208 = 335 ∧ M 128 209 = 336 ∧
    M 1000 1632 = 2631 :=
  by sorry

/-- Block merging gives a comparison tree at every power of two. -/
theorem blocks (m n r : ℕ) : CanMerge m n (m * (r + 1) + n / 2 ^ r - 1) :=
  by sorry

/-- Exact comparison counts on the ray of slope 31/19. -/
theorem ray (t : ℕ) (ht : 1 ≤ t) : M (19 * t) (31 * t) = 50 * t - 1 :=
  by sorry

/-- An independent tree realizes the saving at lengths seven and twelve. -/
theorem seven : M 7 12 = 17 :=
  by sorry

/-- The equality endpoint reaches two exactly when the limiting cost per short key is three. -/
theorem at_two : mu 2 = 3 ↔ lambda = 2 :=
  by sorry

/-- An explicit lower bound for lists of lengths one thousand and two thousand. -/
theorem double_example : 2837 ≤ M 1000 2000 :=
  by sorry

end TapeMerge.Palomar
