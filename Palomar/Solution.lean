module

public import TapeMerge

public section

open Filter Topology Set
namespace TapeMerge.Palomar

theorem affine (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 19 * n ≤ 31 * m + 5) :
    Optimum m n (m + n - 1) :=
  optimum31 endpoint m n hm hn h

theorem affine_large (m n : ℕ) (hm : 15 ≤ m) (hn : m ≤ n)
    (h : 19 * n ≤ 31 * m + 8) : Optimum m n (m + n - 1) :=
  optimum31_large endpoint m n hm hn h

theorem last_exists (m : ℕ) (hm : 1 ≤ m) : ∃ a, Alpha m a :=
  existsAlpha m hm

theorem golden (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ m → Alpha m (a m)) :
    (1 + Real.sqrt 5) / 2 < 13 / 8 ∧ (13 : ℝ) / 8 < 31 / 19 ∧
    (31 : ℝ) / 19 ≤ liminf (fun m => (a m : ℝ) / m) atTop ∧
    ¬ Tendsto (fun m => (a m : ℝ) / m) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) :=
  ⟨ratio_chain.1, ratio_chain.2, liminfAlpha affine a ha, not_tendsto_golden affine a ha⟩

theorem elementary (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 5 * n ≤ 8 * m + 2) :
    Optimum m n (m + n - 1) :=
  optimum8 endpoint m n hm hn h

theorem one_extra (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 5 * n ≤ 8 * m + 3)
    (he : (m, n) ≠ (9, 15)) : Optimum m n (m + n - 1) :=
  one_more_key endpoint m n hm hn h he

theorem exception : M 9 15 = 22 :=
  nine_exact savings canMerge_nine

theorem crossing (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : 8 * n ≤ 13 * m) :
    Optimum m n (m + n - 1) :=
  optimum13 endpoint m n hm hn h

theorem crossing_large (m n : ℕ) (hm : 15 ≤ m) (hn : m ≤ n)
    (h : 8 * n ≤ 13 * m + 4) : Optimum m n (m + n - 1) :=
  optimum13_large endpoint m n hm hn h

theorem endpoint_eight (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : n ≤ L8 m) :
    Optimum m n (m + n - 1) :=
  endpoint8 endpoint m n hm hn h

theorem endpoint_nineteen (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : n ≤ L19 m) :
    Optimum m n (m+n-1) :=
  endpoint m n hm hn h

theorem elementary_savings (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n)
    (hu : 6 * n ≤ 13 * m) (he : 8 * m + 2 < 5 * n) :
    m + n - 1 - M m n ≤
      2 * ((5 * n - 8 * m) / 17) + 1 + (if 13 ≤ (5 * n - 8 * m) % 17 then 1 else 0) :=
  savings17 savings m n hm hn hu he

theorem linear_savings (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n)
    (hu : 12 * n ≤ 25 * m) (he : 31 * m < 19 * n) :
    m + n - 1 - M m n ≤ 5 * ((19 * n - 31 * m) / 206) + 5 :=
  savings206 savings m n hm hn hu he

theorem certificate_savings (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (hu : 36*n ≤ 77*m) :
    m+n-1-M m n ≤ (8*(19*n-(31*m+(if m < 16 then 5 else 11)))+346)/347 :=
  savings m n hm hn hu

theorem outer (t : ℕ) (ht : 1 ≤ t) :
    105 * t - 1 ≤ M (36 * t) (77 * t) :=
  outer_ray savings t ht

theorem twice (m : ℕ) (hm : 1 ≤ m) :
    (47 * m + 16) / 17 ≤ M m (2 * m) + 2 ∧
    (583 * m + 205) / 206 ≤ M m (2 * m) + 6 ∧
    985 / 347 ≤ mu 2 :=
  ⟨double17 savings m hm, double206 savings m hm, mu_two_lower savings⟩

theorem counting (m n : ℕ) : Nat.clog 2 ((m + n).choose m) ≤ M m n :=
  counting_lower m n

theorem gap (m n : ℕ) (hm : 1 ≤ m) (hl : 8*m ≤ 5*n) (hu : n ≤ 2*m) :
    0 < 47 / 17 - Real.logb 2 (27 / 4) ∧
    (47 / 17 - Real.logb 2 (27 / 4)) * m - 2 ≤
      (M m n : ℝ) - Real.logb 2 ((m + n).choose m) :=
  ⟨counting_gap_pos, counting_gap savings m n hm hl hu⟩

theorem limit {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {r : ℝ}
    (hr : 1 ≤ r) (hm : Tendsto m l atTop)
    (hn : Tendsto (fun i => (n i : ℝ) / m i) l (𝓝 r)) :
    Tendsto (fun i => (M (m i) (n i) : ℝ) / m i) l (𝓝 (mu r)) :=
  tendsto_rate hr hm hn

theorem shape : ContinuousOn mu (Ici 1) ∧ MonotoneOn mu (Ici 1) ∧
    ConcaveOn ℝ (Ici 1) mu ∧ {r | 1 ≤ r ∧ mu r = 1 + r} = Icc 1 lambda :=
  ⟨mu_continuous, mu_mono.mono (Ici_subset_Ici.mpr (by norm_num)), mu_concave, equality_interval⟩

theorem first_saving : 31 / 19 ≤ rho0 ∧ rho0 ≤ 5 / 3 :=
  ⟨rho0_lower affine, rho0_le_five_thirds canMerge_nine⟩

theorem threshold_chain (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ m → Alpha m (a m)) :
    rho0 ≤ liminf (fun m => (a m : ℝ) / m) atTop ∧
    liminf (fun m => (a m : ℝ) / m) atTop ≤ limsup (fun m => (a m : ℝ) / m) atTop ∧
    limsup (fun m => (a m : ℝ) / m) atTop ≤ lambda ∧ lambda ≤ 2 :=
  thresholds a ha

theorem rounding {P Q L U : ℤ} {S : Set (ℤ × ℤ)}
    (hp : 0 < P) (_hq : 0 < Q) (cop : IsCoprime Q P)
    (wide : ∀ ab ∈ S, P - 1 ≤ ab.2 - ab.1)
    (hmin : IsLeast (Prod.fst '' S) L) (hmax : IsGreatest (Prod.snd '' S) U) :
    (∀ i : ℤ, 1 ≤ i → ∃ y Y : ℤ,
      (∃ ab ∈ S, ab.1 ≤ P * y - Q * i ∧ P * y - Q * i ≤ ab.2) ∧
      (∃ ab ∈ S, ab.1 ≤ P * Y - Q * (i - 1) ∧ P * Y - Q * (i - 1) ≤ ab.2) ∧
      ∀ j : ℤ, y < j ∨ j < Y) ↔ Q + 2 * P - 1 ≤ U - L :=
  TapeMerge.span hp _hq cop wide hmin hmax

theorem last_merge (p N : ℕ) (hp : 16 ≤ p) (hl : 2 * p ≤ N)
    (hu : N ≤ p + (31 * p + 8) / 19) : Optimum p (N - p) (N - 1) :=
  final_merge endpoint p N hp hl hu

theorem examples :
    M 95 155 = 249 ∧ M 100 160 = 259 ∧ M 128 208 = 335 ∧ M 128 209 = 336 ∧
    M 1000 1632 = 2631 :=
  endpoint_examples endpoint

theorem blocks (m n r : ℕ) : CanMerge m n (m * (r + 1) + n / 2 ^ r - 1) :=
  blockMerge m n r

theorem ray (t : ℕ) (ht : 1 ≤ t) : M (19 * t) (31 * t) = 50 * t - 1 :=
  exact_ray endpoint t ht

theorem seven : M 7 12 = 17 :=
  seven_exact savings

theorem at_two : mu 2 = 3 ↔ lambda = 2 :=
  mu_two_iff

theorem double_example : 2837 ≤ M 1000 2000 :=
  TapeMerge.double_example savings

end TapeMerge.Palomar
