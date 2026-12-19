module

public import TapeMerge.Threshold
public import TapeMerge.Split
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The asymptotic comparison rate

Packing copies of a finite merge gives lower bounds for larger merges. The
optimal rates of blocks fitting a rectangle of width one and height r have a
supremum. Rounding the number of copies down shows that this supremum is the
limit for all sequences of lengths whose ratio tends to r.
-/

@[expose] public section

namespace TapeMerge

open Filter Topology Set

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

theorem M_optimum (m n : ℕ) : Optimum m n (M m n) :=
  ⟨Nat.sInf_mem (s := {k | CanMerge m n k}) ⟨_, tapeUpper m n⟩,
    fun _ h => Nat.sInf_le (s := {k | CanMerge m n k}) h⟩

theorem Optimum.eq_M {m n k : ℕ} (h : Optimum m n k) : M m n = k :=
  Nat.le_antisymm ((M_optimum m n).2 _ h.1) (h.2 _ (M_optimum m n).1)

theorem M_le_tape (m n : ℕ) : M m n ≤ m + n - 1 :=
  (M_optimum m n).2 _ (tapeUpper m n)

/-- Any solving tree has an input attaining at least the minimum worst-case cost. -/
theorem score_M (m n : ℕ) : Score m n (Valid m n) (fun _ => True) (M m n) := by
  intro t ht
  by_cases h : M m n = 0
  · exact ⟨fun _ => 0, ⟨fun _ _ _ => Nat.zero_le _, fun _ _ _ _ _ => le_rfl⟩,
      trivial, h.le.trans (Nat.zero_le _)⟩
  by_contra fail
  have bound : CanMerge m n (M m n - 1) := by
    refine ⟨t, ht, ?_⟩
    intro w hw
    have hn : ¬ M m n ≤ cost w t := fun he => fail ⟨w, hw, trivial, he⟩
    omega
  have := (M_optimum m n).2 _ bound
  omega

theorem Score.le_M {m n k : ℕ} {D : Word → Prop} (h : Score m n (Valid m n) D k) :
    k ≤ M m n := by
  obtain ⟨t, ht, hc⟩ := (M_optimum m n).1
  obtain ⟨w, hw, _, he⟩ := h t ht
  exact he.trans (hc w hw)

/-- Restrict inputs to a concatenation of independent blocks. -/
theorem M_superadditive (m n p q : ℕ) : M m n + M p q ≤ M (m + p) (n + q) := by
  apply Score.le_M (D := fun _ => True)
  refine (score_M m n).split (c := 0) (score_M p q) rfl rfl
    (fun _ h => h) (fun _ h => h) ?_ (fun _ _ _ _ _ _ => trivial)
  intro w z hw hz _
  exact join_valid rfl rfl (Nat.zero_le _) hw hz (.inr fun _ => Nat.zero_le _)

/-- Padding either list with known final keys cannot reduce the cost. -/
theorem M_mono {m n p q : ℕ} (hm : m ≤ p) (hn : n ≤ q) : M m n ≤ M p q := by
  have := M_superadditive m n (p - m) (q - n)
  rw [Nat.add_sub_of_le hm, Nat.add_sub_of_le hn] at this
  omega

theorem repeat_M (p q k : ℕ) : k * M p q ≤ M (k * p) (k * q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (M_superadditive _ _ _ _)

private def blocks (r : ℝ) : Set ℝ :=
  {x : ℝ | ∃ p q : ℕ, ∃ c : ℝ, 0 ≤ c ∧ c * p ≤ 1 ∧ c * q ≤ r ∧ x = c * M p q}

private theorem blocks_nonempty {r : ℝ} (hr : 0 ≤ r) : (blocks r).Nonempty :=
  ⟨_, 0, 0, 0, le_rfl, by norm_num, by simpa, rfl⟩

private theorem block_bound {r x : ℝ} (hx : x ∈ blocks r) : x ≤ 1 + r := by
  obtain ⟨p, q, c, hc, hp, hq, rfl⟩ := hx
  have hm : (M p q : ℝ) ≤ (p : ℝ) + q := by
    exact_mod_cast (M_le_tape p q).trans (Nat.sub_le _ _)
  exact (mul_le_mul_of_nonneg_left hm hc).trans (by rw [mul_add]; exact add_le_add hp hq)

private theorem block_le_mu {p q : ℕ} {c r : ℝ}
    (hc : 0 ≤ c) (hp : c * p ≤ 1) (hq : c * q ≤ r) :
    c * M p q ≤ mu r :=
  le_csSup (s := blocks r) ⟨_, fun _ h => block_bound h⟩ ⟨p, q, c, hc, hp, hq, rfl⟩

/-- The tape bound applies to every normalized block. -/
theorem mu_le_tape {r : ℝ} (hr : 0 ≤ r) : mu r ≤ 1 + r :=
  csSup_le (blocks_nonempty hr) (fun _ h => block_bound h)

/-- The pairwise binary merge bound gives strict savings for r > 2. -/
theorem mu_le_binary {r : ℝ} (hr : 0 ≤ r) : mu r ≤ 2 + r / 2 := by
  refine csSup_le (blocks_nonempty hr) ?_
  rintro _ ⟨p, q, c, hc, hp, hq, rfl⟩
  have hm : (M p q : ℝ) ≤ 2 * (p : ℝ) + (q : ℝ) / 2 := by
    have h := ((M_optimum p q).2 _ (binaryMerge p q)).trans (Nat.sub_le _ _)
    have h' : (M p q : ℝ) ≤ 2 * (p : ℝ) + ((q / 2 : ℕ) : ℝ) := by exact_mod_cast h
    exact h'.trans (by gcongr; exact_mod_cast (Nat.cast_div_le (m := q) (n := 2) (α := ℝ)))
  exact (mul_le_mul_of_nonneg_left hm hc).trans (by linarith)

theorem mu_mono : MonotoneOn mu (Ici 0) := by
  intro r hr s _ hrs
  refine csSup_le (blocks_nonempty hr) ?_
  rintro _ ⟨p, q, c, hc, hp, hq, rfl⟩
  exact block_le_mu hc hp (hq.trans hrs)

/-- Reducing the scale by r/s fits every block at s into the smaller rectangle at r. -/
private theorem mu_diff {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    mu s - mu r ≤ 2 * (s - r) := by
  have hr' : 0 < r := by linarith
  have hs : 0 < s := by linarith
  rw [sub_le_iff_le_add]
  refine csSup_le (blocks_nonempty hs.le) ?_
  rintro _ ⟨p, q, c, hc, hp, hq, rfl⟩
  have hd : 0 ≤ r / s := div_nonneg hr'.le hs.le
  have h : (r / s * c) * M p q ≤ mu r := by
    apply block_le_mu (mul_nonneg hd hc)
    · rw [mul_assoc]
      have := mul_le_mul_of_nonneg_left hp hd
      exact this.trans (by rw [mul_one]; exact (div_le_one hs).mpr hrs)
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hq hd).trans (by rw [div_mul_cancel₀ _ hs.ne'])
  have h' : r * (c * M p q) ≤ mu r * s := by
    rw [mul_assoc, div_mul_eq_mul_div] at h
    exact (div_le_iff₀ hs).mp h
  have h₂ : mu r ≤ 2 * r := by linarith [mu_le_tape hr'.le]
  apply le_of_mul_le_mul_left _ hr'
  linarith [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hrs)]

theorem mu_continuous : ContinuousOn mu (Ici 1) := by
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  refine ⟨ε / 2, by linarith, ?_⟩
  intro s hs h
  rw [Real.dist_eq, abs_lt] at h ⊢
  rcases le_total r s with hrs | hsr
  · have := mu_mono (show r ∈ Ici (0 : ℝ) from le_trans zero_le_one hr)
      (show s ∈ Ici (0 : ℝ) from le_trans zero_le_one hs) hrs
    constructor <;> linarith [mu_diff hr hrs]
  · have := mu_mono (show s ∈ Ici (0 : ℝ) from le_trans zero_le_one hs)
      (show r ∈ Ici (0 : ℝ) from le_trans zero_le_one hr) hsr
    constructor <;> linarith [mu_diff hs hsr]

private theorem scaled_le_mu {m n : ℕ} {t r : ℝ}
    (ht : 0 < t) (hm : (m : ℝ) ≤ t) (hn : (n : ℝ) ≤ r * t) :
    (M m n : ℝ) / t ≤ mu r := by
  rw [div_eq_inv_mul]
  apply block_le_mu (inv_nonneg.mpr ht.le)
  · rw [← div_eq_inv_mul, div_le_iff₀ ht, one_mul]
    exact hm
  · rw [← div_eq_inv_mul, div_le_iff₀ ht]
    exact hn

/-- A fixed finite block with capacity to spare fits repeatedly into every sufficiently
large merge approaching the given slope. -/
private theorem fit_blocks {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {r c : ℝ} {p q : ℕ}
    (hm : Tendsto m l atTop) (hn : Tendsto (fun i => (n i : ℝ) / m i) l (𝓝 r))
    (hc : 0 ≤ c) (hp : c * p ≤ 1) (hq : c * q < r) :
    ∀ᶠ i in l, ⌊c * (m i : ℝ)⌋₊ * M p q ≤ M (m i) (n i) := by
  filter_upwards [hm.eventually_ge_atTop 1, hn.eventually_const_le hq] with i hi he
  have hmi : 0 < (m i : ℝ) := Nat.cast_pos.mpr hi
  have hf := Nat.floor_le (mul_nonneg hc hmi.le)
  refine (repeat_M p q _).trans (M_mono ?_ ?_)
  · have h₁ := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg p)
    have h₂ := mul_le_mul_of_nonneg_right hp hmi.le
    have h : (⌊c * (m i : ℝ)⌋₊ : ℝ) * p ≤ m i := by linarith
    exact_mod_cast h
  · have h₁ := mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg q)
    have h₂ := (le_div_iff₀ hmi).mp he
    have h : (⌊c * (m i : ℝ)⌋₊ : ℝ) * q ≤ n i := by linarith
    exact_mod_cast h

/-- **Proposition 10** (`limit`). The same rate holds along any lengths approaching r,
including a sequence approaching one from below. -/
theorem tendsto_rate {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {r : ℝ}
    (hr : 1 ≤ r) (hm : Tendsto m l atTop)
    (hn : Tendsto (fun i => (n i : ℝ) / m i) l (𝓝 r)) :
    Tendsto (fun i => (M (m i) (n i) : ℝ) / m i) l (𝓝 (mu r)) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    by_cases hx0 : x < 0
    · exact Eventually.of_forall fun _ =>
        hx0.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    obtain ⟨_, ⟨p, q, c, hc, hp, hq, rfl⟩, h⟩ :=
      exists_lt_of_lt_csSup (blocks_nonempty (le_trans zero_le_one hr)) hx
    have hM : 0 < (M p q : ℝ) := by
      by_contra! h'
      exact hx0 (h.trans_le (mul_nonpos_of_nonneg_of_nonpos hc h'))
    obtain ⟨d, hd, hdc⟩ := exists_between ((div_lt_iff₀ hM).mpr h)
    have hd0 : 0 ≤ d := (div_nonneg (le_of_not_gt hx0) hM.le).trans hd.le
    have hdp : d * p ≤ 1 :=
      (mul_le_mul_of_nonneg_right hdc.le (Nat.cast_nonneg p)).trans hp
    have hdq : d * q < r := by
      rcases Nat.eq_zero_or_pos q with he | he
      · rw [he, Nat.cast_zero, mul_zero]
        exact lt_of_lt_of_le zero_lt_one hr
      · exact (mul_lt_mul_of_pos_right hdc (Nat.cast_pos.mpr he)).trans_le hq
    have ht := ((tendsto_nat_floor_mul_div_atTop hd0).comp
      (tendsto_natCast_atTop_atTop.comp hm)).mul_const (M p q : ℝ)
    filter_upwards [fit_blocks hm hn hd0 hdp hdq, ht.eventually_const_lt
      ((div_lt_iff₀ hM).mp hd)] with i hf he
    apply he.trans_le
    change (⌊d * (m i : ℝ)⌋₊ : ℝ) / (m i : ℝ) * M p q ≤ _
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hf) (Nat.cast_nonneg _)
  · intro x hx
    have hmax : Tendsto (fun i => max 1 ((n i : ℝ) / m i)) l (𝓝[Ici 1] r) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ => le_max_left _ _⟩
      simpa [max_eq_right hr] using (tendsto_const_nhds (x := (1 : ℝ))).max hn
    have ht := (mu_continuous r hr).tendsto.comp hmax
    filter_upwards [hm.eventually_ge_atTop 1, ht.eventually_lt_const hx] with i hi he
    apply lt_of_le_of_lt _ he
    have hmi : 0 < (m i : ℝ) := Nat.cast_pos.mpr hi
    exact scaled_le_mu hmi le_rfl ((div_le_iff₀ hmi).mp (le_max_right _ _))

private theorem mul_mu_le {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h : ∀ x ∈ blocks r, a * x ≤ b) : a * mu r ≤ b := by
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨x, hx⟩ := blocks_nonempty hr
    simpa using h x hx
  · rw [← le_div_iff₀' ha]
    exact csSup_le (blocks_nonempty hr) (fun x hx => (le_div_iff₀' ha).mpr (h x hx))

private theorem floor_fit {c a t r : ℝ} {p : ℕ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (ht : 0 < t) (hp : c * p ≤ r) :
    (⌊a * c * t⌋₊ : ℝ) * p ≤ a * r * t := by
  have h := Nat.floor_le (mul_nonneg (mul_nonneg ha hc) ht.le)
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg p)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha) ht.le]

private theorem mix_blocks {r s a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ∈ blocks r) (hy : y ∈ blocks s) :
    a * x + b * y ≤ mu (a * r + b * s) := by
  obtain ⟨p, q, c, hc, hp, hq, rfl⟩ := hx
  obtain ⟨u, v, d, hd, hu, hv, rfl⟩ := hy
  have hc' := (tendsto_nat_floor_mul_div_atTop (mul_nonneg ha hc)).mul_const (M p q : ℝ)
  have hd' := (tendsto_nat_floor_mul_div_atTop (mul_nonneg hb hd)).mul_const (M u v : ℝ)
  rw [← mul_assoc, ← mul_assoc]
  apply le_of_tendsto (hc'.add hd')
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let k := ⌊a * c * t⌋₊
  let l := ⌊b * d * t⌋₊
  have h₁ : ((k * p + l * u : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (add_le_add (floor_fit hc ha ht hp) (floor_fit hd hb ht hu)).trans
      (by rw [mul_one, mul_one, ← add_mul, hab, one_mul])
  have h₂ : ((k * q + l * v : ℕ) : ℝ) ≤ (a * r + b * s) * t := by
    push_cast
    rw [add_mul]
    exact add_le_add (floor_fit hc ha ht hq) (floor_fit hd hb ht hv)
  have h₃ : k * M p q + l * M u v ≤ M (k * p + l * u) (k * q + l * v) :=
    (Nat.add_le_add (repeat_M _ _ _) (repeat_M _ _ _)).trans (M_superadditive _ _ _ _)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast h₃) ht.le).trans
    (scaled_le_mu ht h₁ h₂)

/-- Combine blocks in the desired first-length proportion. Taking the supremum
over blocks gives concavity at all real slopes. -/
theorem mu_concave : ConcaveOn ℝ (Ici 1) mu := by
  refine ⟨convex_Ici 1, ?_⟩
  intro r hr s hs a b ha hb hab
  simp only [smul_eq_mul]
  rw [← le_sub_iff_add_le]
  apply mul_mu_le (le_trans zero_le_one hr) ha
  intro x hx
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply mul_mu_le (le_trans zero_le_one hs) hb
  intro y hy
  rw [le_sub_iff_add_le, add_comm]
  exact mix_blocks ha hb hab hx hy

/-- A sequence of equality instances approaching a slope forces equality at its rate. -/
theorem mu_eq_of_optimum {ι : Type*} {l : Filter ι} [l.NeBot] {m n : ι → ℕ} {r : ℝ}
    (hr : 1 ≤ r) (hm : Tendsto m l atTop)
    (hn : Tendsto (fun i => (n i : ℝ) / m i) l (𝓝 r))
    (he : ∀ᶠ i in l, Optimum (m i) (n i) (m i + n i - 1)) : mu r = 1 + r := by
  apply tendsto_nhds_unique (tendsto_rate hr hm hn)
  have ht := (hn.const_add 1).sub ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hm)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [he, hm.eventually_ge_atTop 1] with i hi hmi
  have hp : 0 < (m i : ℝ) := Nat.cast_pos.mpr hmi
  dsimp
  rw [hi.eq_M, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, sub_div, add_div,
    div_self hp.ne']

theorem mu_one : mu 1 = 2 := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) / m) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (div_self (Nat.cast_pos.mpr hm : 0 < (m : ℝ)).ne').symm
  have h : mu 1 = 1 + 1 :=
    mu_eq_of_optimum (m := id) (n := id) le_rfl tendsto_id ht
      ((eventually_ge_atTop 1).mono (fun m hm => alternating m m hm le_rfl (by omega)))
  linarith

private def equalitySet := {r : ℝ | 1 ≤ r ∧ mu r = 1 + r}

private theorem eq_one : 1 ∈ equalitySet :=
  ⟨le_rfl, by linarith [mu_one]⟩

private theorem eq_le_two {r : ℝ} (h : r ∈ equalitySet) : r ≤ 2 := by
  obtain ⟨hr, he⟩ := h
  linarith [mu_le_binary (le_trans zero_le_one hr)]

private theorem lambda_mem : lambda ∈ equalitySet := by
  have hc : IsClosed equalitySet :=
    isClosed_Ici.isClosed_eq mu_continuous (continuousOn_const.add continuousOn_id)
  exact hc.csSup_mem ⟨_, eq_one⟩ ⟨2, fun _ h => eq_le_two h⟩

theorem lambda_le_two : lambda ≤ 2 := eq_le_two lambda_mem

/-- The zero set of the asymptotic saving is the closed interval from one to λ. -/
theorem equality_interval : {r | 1 ≤ r ∧ mu r = 1 + r} = Icc 1 lambda := by
  have hconv : Convex ℝ equalitySet := by
    intro r hr s hs a b ha hb hab
    have he := mu_concave.2 hr.1 hs.1 ha hb hab
    have ht := mu_concave.1 hr.1 hs.1 ha hb hab
    refine ⟨ht, le_antisymm (mu_le_tape (le_trans zero_le_one ht)) ?_⟩
    rw [hr.2, hs.2] at he
    simp only [smul_eq_mul] at he ⊢
    linarith
  apply Set.Subset.antisymm
  · exact fun r hr => ⟨hr.1, le_csSup (s := equalitySet) ⟨2, fun _ h => eq_le_two h⟩ hr⟩
  exact hconv.ordConnected.out eq_one lambda_mem

theorem mu_two_iff : mu 2 = 3 ↔ lambda = 2 := by
  have h : (2 : ℝ) ∈ {r | 1 ≤ r ∧ mu r = 1 + r} ↔ (2 : ℝ) ∈ Icc 1 lambda :=
    Set.ext_iff.mp equality_interval 2
  simp only [Set.mem_ofPred_eq, Set.mem_Icc] at h
  constructor
  · intro he
    exact le_antisymm lambda_le_two (h.mp ⟨by norm_num, by linarith⟩).2
  · intro he
    linarith [(h.mpr ⟨by norm_num, he.ge⟩).2]

private def savingSet :=
  {r : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ m ≤ n ∧ M m n < m + n - 1 ∧ r = (n : ℝ) / m}

private theorem saving_nonempty : savingSet.Nonempty := by
  refine ⟨_, 1, 3, by decide, by decide, ?_, rfl⟩
  have := (M_optimum 1 3).2 _ (binaryMerge 1 3)
  omega

private theorem saving_bddBelow : BddBelow savingSet := by
  refine ⟨1, ?_⟩
  rintro _ ⟨m, n, hm, hmn, _, rfl⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm : 0 < (m : ℝ)), one_mul]
  exact_mod_cast hmn

theorem rho0_le_of_saving {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (h : M m n < m + n - 1) : rho0 ≤ (n : ℝ) / m :=
  csInf_le saving_bddBelow ⟨m, n, hm, hmn, h, rfl⟩

theorem rho0_lower
    (h : ∀ m n : ℕ, 1 ≤ m → m ≤ n → 19 * n ≤ 31 * m + 5 → Optimum m n (m + n - 1)) :
    31 / 19 ≤ rho0 := by
  refine le_csInf saving_nonempty ?_
  rintro _ ⟨m, n, hm, hmn, hs, rfl⟩
  have h' : 31 * m ≤ 19 * n := by
    by_contra! hn
    exact hs.ne (h _ _ hm hmn (by omega)).eq_M
  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hm : 0 < (m : ℝ)), mul_comm _ (19 : ℝ)]
  exact_mod_cast h'

theorem optimum_of_lt_rho0 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (h : (n : ℝ) / m < rho0) : Optimum m n (m + n - 1) := by
  have he := le_antisymm (M_le_tape m n)
    (le_of_not_gt (fun hs => h.not_ge (rho0_le_of_saving hm hmn hs)))
  rw [← he]
  exact M_optimum m n

/-- The last equality and the onset of positive-density savings bound each other
in one direction. A saving always occurs just beyond the last equality. -/
theorem thresholds (a : ℕ → ℕ) (ha : ∀ m, 1 ≤ m → Alpha m (a m)) :
    rho0 ≤ liminf (fun m => (a m : ℝ) / m) atTop ∧
    liminf (fun m => (a m : ℝ) / m) atTop ≤ limsup (fun m => (a m : ℝ) / m) atTop ∧
    limsup (fun m => (a m : ℝ) / m) atTop ≤ lambda ∧ lambda ≤ 2 := by
  let u := fun m => (a m : ℝ) / m
  have hl : ∀ᶠ m in atTop, 1 ≤ u m := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp [u]
    rw [le_div_iff₀ (Nat.cast_pos.mpr hm : 0 < (m : ℝ)), one_mul]
    exact_mod_cast (ha m hm).1
  have hu : ∀ᶠ m in atTop, u m ≤ 2 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp [u]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm : 0 < (m : ℝ))]
    exact_mod_cast optimum_le_double hm (ha m hm).2.1
  have h₁ := isBoundedUnder_of_eventually_ge hl
  have h₂ := isBoundedUnder_of_eventually_le hu
  refine ⟨?_, liminf_le_limsup h₂ h₁, ?_, lambda_le_two⟩
  · have ht : Tendsto (fun m : ℕ => rho0 - 1 / m) atTop (𝓝 rho0) := by
      simpa using (tendsto_const_nhds (x := rho0)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    refine ht.liminf_eq.ge.trans (liminf_le_liminf ?_ ht.isBoundedUnder_ge
      h₂.isCoboundedUnder_ge)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' := (ha m hm).1
    have hs : M m (a m + 1) < m + (a m + 1) - 1 := by
      by_contra! h'
      have he := le_antisymm (M_le_tape m (a m + 1)) h'
      have := (ha m hm).2.2 _ (show m ≤ a m + 1 by omega)
        (by rw [← he]; exact M_optimum m _)
      omega
    have h := rho0_le_of_saving hm (by omega) hs
    rw [Nat.cast_add, Nat.cast_one, add_div] at h
    exact sub_le_iff_le_add.mpr h
  · obtain ⟨f, hf, ht⟩ := exists_seq_tendsto_limsup h₁.isCoboundedUnder_le h₂
    have hs : 1 ≤ limsup u atTop := ge_of_tendsto hf (ht.eventually hl)
    have he := mu_eq_of_optimum (m := f) (n := a ∘ f) hs ht hf
      ((ht.eventually_ge_atTop 1).mono (fun i hi => (ha _ hi).2.1))
    exact le_csSup (s := equalitySet) ⟨2, fun _ h => eq_le_two h⟩ ⟨hs, he⟩

end TapeMerge
