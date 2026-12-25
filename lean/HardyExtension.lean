module

public import Hardy

@[expose] public section

/-!
# Extension of weights from the nonnegative integers

A direct proof of the extension required for Corollary 6. We construct the negative
weights from a sum of elementary functions. For eventual log-concavity it suffices
to take two derivatives of each summand separately. The bilateral spectral condition
follows from sublinear oscillation of the logarithm.

`TI.Hardy.ev62` supplies the extension in Proposition 6.2 of Esterle and Volberg.
`TI.Hardy.corollary_of_EV58` then uses only the representation statement `EV58`.
-/

open Filter Topology
noncomputable section
namespace TI.Hardy

namespace Extension

/-! ## A decreasing sum of reciprocal affine functions of the logarithm -/

/-- The paper numbers the summands starting at one. -/
private def q (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

private lemma q_pos (j : ℕ) : 0 < q j := by unfold q; positivity

private lemma q_sum : Summable q := by
  exact (summable_nat_add_iff 1).2
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))

private structure Scale where
  η : ℕ → ℝ
  pos : ∀ j, 0 < η j
  small : ∀ j, η j ≤ 1/4

private def D (a x : ℝ) : ℝ := 1 + a * Real.log x

private lemma one_le_D {a : ℝ} (ha : 0 < a) (n : ℕ) : 1 ≤ D a n :=
  le_add_of_nonneg_right (mul_nonneg ha.le (Real.log_natCast_nonneg _))

private lemma D_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < D a n :=
  zero_lt_one.trans_le (one_le_D ha n)

private lemma log_mono_nat {m n : ℕ} (hmn : m ≤ n) : Real.log m ≤ Real.log n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by positivity) (by exact_mod_cast hmn)

private lemma D_mono {a : ℝ} (ha : 0 < a) {m n : ℕ} (hmn : m ≤ n) :
    D a m ≤ D a n :=
  add_le_add_right (mul_le_mul_of_nonneg_left (log_mono_nat hmn) ha.le) _

private def h (d : Scale) (n : ℕ) : ℝ := ∑' j, q j / D (d.η j) n

private def g (d : Scale) (n : ℕ) : ℝ := n * h d n

private lemma h_sum (d : Scale) (n : ℕ) : Summable fun j => q j / D (d.η j) n :=
  Summable.of_nonneg_of_le (fun j => (div_pos (q_pos j) (D_pos (d.pos j) n)).le)
    (fun j => div_le_self (q_pos j).le (one_le_D (d.pos j) n)) q_sum

private lemma term_le_h (d : Scale) (n j : ℕ) : q j / D (d.η j) n ≤ h d n :=
  (h_sum d n).le_tsum j fun k _ => (div_pos (q_pos k) (D_pos (d.pos k) n)).le

private lemma h_pos (d : Scale) (n : ℕ) : 0 < h d n :=
  (div_pos (q_pos 0) (D_pos (d.pos 0) n)).trans_le (term_le_h d n 0)

private lemma h_anti (d : Scale) : Antitone (h d) := by
  intro m n hmn
  exact (h_sum d n).tsum_le_tsum (fun j => div_le_div_of_nonneg_left
    (q_pos j).le (D_pos (d.pos j) m) (D_mono (d.pos j) hmn)) (h_sum d m)

private lemma h_lim (d : Scale) : Tendsto (h d) atTop (𝓝 0) := by
  have hterm : ∀ j, Tendsto (fun n : ℕ => q j / D (d.η j) n) atTop (𝓝 0) := by
    intro j
    have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
        (ht.const_mul_atTop (d.pos j)))
  have hb : ∀ n j : ℕ, ‖q j / D (d.η j) n‖ ≤ q j := by
    intro n j
    rw [Real.norm_of_nonneg (div_pos (q_pos j) (D_pos (d.pos j) n)).le]
    exact div_le_self (q_pos j).le (one_le_D (d.pos j) n)
  simpa only [tsum_zero, h] using! tendsto_tsum_of_dominated_convergence
    (f := fun n j => q j / D (d.η j) (n : ℕ)) (g := fun _ => 0)
    q_sum hterm (Eventually.of_forall hb)

private lemma g_pos (d : Scale) {n : ℕ} (hn : 0 < n) : 0 < g d n :=
  mul_pos (by exact_mod_cast hn) (h_pos d n)

private lemma g_mono (d : Scale) : Monotone (g d) := by
  intro m n hmn
  unfold g h
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine ((h_sum d m).mul_left (m : ℝ)).tsum_le_tsum ?_ ((h_sum d n).mul_left (n : ℝ))
  intro j
  have ha := d.pos j
  have ha' : d.η j ≤ 1 := (d.small j).trans (by norm_num)
  have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
  rw [mul_div_left_comm _ (q j), mul_div_left_comm _ (q j)]
  apply mul_le_mul_of_nonneg_left _ (q_pos j).le
  rcases m.eq_zero_or_pos with rfl | hm'
  · rw [Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg n) (D_pos ha n).le
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm'
  have hn₀ := hm₀.trans_le hm
  have haux : (m : ℝ) * (Real.log n - Real.log m) ≤ n - (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn₀ hm₀)
    rw [Real.log_div hn₀.ne' hm₀.ne', le_sub_iff_add_le, le_div_iff₀ hm₀] at h
    linarith
  rw [div_le_div_iff₀ (D_pos ha m) (D_pos ha n)]
  have haux' := mul_le_mul_of_nonneg_left haux ha.le
  have haux'' := mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hm)
  have hmD := mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg ha.le (Real.log_natCast_nonneg m))
  unfold D
  linarith

private lemma g_subadd (d : Scale) (m n : ℕ) : g d (m + n) ≤ g d m + g d n := by
  unfold g
  rw [Nat.cast_add, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h_anti d (Nat.le_add_right m n)) (by positivity))
    (mul_le_mul_of_nonneg_left (h_anti d (Nat.le_add_left n m)) (by positivity))

/-! ## Uniform control of logarithmic oscillation -/

private def forward (σ : ℕ → ℝ) (n : ℕ) : ℝ := ⨆ p : ℕ, σ (n + p) / σ p

private lemma bpos {σ : ℕ → ℝ} (hσ : SPlus σ) (n : ℕ) : 0 < backward σ n :=
  (div_pos (hσ.pos 0) (hσ.pos (n + 0))).trans_le (le_ciSup (hσ.ratios_bounded n).1 0)

private lemma fpos {σ : ℕ → ℝ} (hσ : SPlus σ) (n : ℕ) : 0 < forward σ n :=
  (div_pos (hσ.pos (n + 0)) (hσ.pos 0)).trans_le (le_ciSup (hσ.ratios_bounded n).2 0)

private lemma log_root {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hlim : Tendsto (fun n : ℕ => u n ^ (n : ℝ)⁻¹) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => Real.log (u n) / n) atTop (𝓝 0) := by
  have h := hlim.log one_ne_zero
  rw [Real.log_one] at h
  exact h.congr fun n => by rw [Real.log_rpow (hu n), div_eq_inv_mul]

private lemma linear_bound {u : ℕ → ℝ} (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, ∀ n : ℕ, u n ≤ C + ε * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually_lt_const he)
  obtain ⟨A, hA⟩ := ((Set.finite_Iio (N + 1)).image u).bddAbove
  refine ⟨max A 0, fun n => ?_⟩
  rcases le_or_gt n N with hn | hn
  · have h : u n ≤ A := hA ⟨n, Nat.lt_succ_of_le hn, rfl⟩
    exact (h.trans (le_max_left _ _)).trans (le_add_of_nonneg_right (by positivity))
  · have h : 0 < n := Nat.zero_lt_of_lt hn
    exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < n)).1 (hN n hn.le)).le.trans
      (le_add_of_nonneg_left (le_max_right _ _))

/-- Oscillation on intervals of length at most `n`. -/
private def Slow (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ i j n : ℕ, i ≤ j + n → j ≤ i + n →
    f i - f j ≤ C + ε * n

private lemma sigma_slow {σ : ℕ → ℝ} (hσ : SPlus σ) : Slow (fun i => Real.log (σ i)) := by
  intro ε he
  obtain ⟨B, hB⟩ := linear_bound (u := fun n => Real.log (backward σ n))
    (log_root (bpos hσ) hσ.backward_root) he
  obtain ⟨F, hF⟩ := linear_bound (u := fun n => Real.log (forward σ n))
    (log_root (fpos hσ) hσ.forward_root) he
  refine ⟨max B F, fun i j n hi hj => ?_⟩
  rw [← Real.log_div (hσ.pos i).ne' (hσ.pos j).ne']
  rcases le_total i j with hij | hij
  · have h : σ i / σ j ≤ backward σ (j - i) := by
      simpa only [Nat.sub_add_cancel hij, backward] using! le_ciSup (hσ.ratios_bounded (j-i)).1 i
    refine ((Real.log_le_log (div_pos (hσ.pos _) (hσ.pos _)) h).trans (hB _)).trans ?_
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j - i ≤ n by omega)) he.le)
  · have h : σ i / σ j ≤ forward σ (i - j) := by
      simpa only [Nat.sub_add_cancel hij, forward] using! le_ciSup (hσ.ratios_bounded (i-j)).2 j
    refine ((Real.log_le_log (div_pos (hσ.pos _) (hσ.pos _)) h).trans (hF _)).trans ?_
    exact add_le_add (le_max_right _ _)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show i - j ≤ n by omega)) he.le)

private lemma g_slow (d : Scale) : Slow (g d) := by
  intro ε he
  have hlim : Tendsto (fun n : ℕ => g d n / n) atTop (𝓝 0) := by
    refine (h_lim d).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    rw [g, mul_div_cancel_left₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]
  obtain ⟨C, hC⟩ := linear_bound hlim he
  refine ⟨C, fun i j n hi _ => ?_⟩
  rw [sub_le_iff_le_add, add_comm _ (g d j)]
  exact (g_mono d hi).trans ((g_subadd d j n).trans (add_le_add le_rfl (hC n)))

private def weight (σ : ℕ → ℝ) (d : Scale) (n : ℤ) : ℝ :=
  if n < 0 then Real.exp (g d (-n).toNat) else σ n.toNat

private lemma weight_pos {σ : ℕ → ℝ} (hσ : SPlus σ) (d : Scale) (n : ℤ) : 0 < weight σ d n := by
  unfold weight
  split
  · exact Real.exp_pos _
  · exact hσ.pos _

private lemma weight_plus (σ : ℕ → ℝ) (d : Scale) : plus (weight σ d) = σ := by
  funext n
  simp [plus, weight]

private lemma weight_neg (σ : ℕ → ℝ) (d : Scale) {n : ℕ} (hn : 0 < n) :
    Real.log (weight σ d (-(n : ℤ))) = g d n := by
  simp [weight, hn]

private lemma log_weight (σ : ℕ → ℝ) (d : Scale) (n : ℤ) :
    Real.log (weight σ d n) =
      Real.log (σ n.toNat) + g d (-n).toNat - (if n < 0 then Real.log (σ 0) else 0) := by
  by_cases hn : n < 0
  · simp [weight, hn, show n.toNat = 0 by omega]
  · simp [weight, hn, show (-n).toNat = 0 by omega, g]

private lemma weight_slow {σ : ℕ → ℝ} (hσ : SPlus σ) (d : Scale)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ n p : ℤ, Real.log (weight σ d (n + p)) - Real.log (weight σ d p) ≤
      C + ε * n.natAbs := by
  obtain ⟨A, hA⟩ := sigma_slow hσ (ε/2) (half_pos he)
  obtain ⟨B, hB⟩ := g_slow d (ε/2) (half_pos he)
  refine ⟨A + B + 2 * |Real.log (σ 0)|, fun n p => ?_⟩
  rw [log_weight, log_weight]
  have h₁ := hA (n + p).toNat p.toNat n.natAbs (by omega) (by omega)
  have h₂ := hB (-(n + p)).toNat (-p).toNat n.natAbs (by omega) (by omega)
  split_ifs <;> linarith [le_abs_self (Real.log (σ 0)), neg_le_abs (Real.log (σ 0))]

private lemma natAbs_atTop : Tendsto (fun n : ℤ => (n.natAbs : ℝ)) cofinite atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop.2 fun k : ℕ => ?_
  filter_upwards [(Set.finite_Icc (-(k : ℤ)) k).compl_mem_cofinite] with n hn
  simp only [Set.mem_compl_iff, Set.mem_Icc] at hn
  omega

/-- A logarithmic oscillation estimate gives the required two-sided spectral condition,
including uniformity in the starting point of a shift. -/
private lemma weight_S {σ : ℕ → ℝ} (hσ : SPlus σ) (d : Scale) : S (weight σ d) := by
  let w := weight σ d
  have hw : ∀ n, 0 < w n := weight_pos hσ d
  have hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n p : ℤ,
      Real.log (w (n + p) / w p) ≤ C + ε * n.natAbs := by
    intro ε he
    obtain ⟨C, hC⟩ := weight_slow hσ d he
    refine ⟨C, fun n p => ?_⟩
    rw [Real.log_div (hw _).ne' (hw _).ne']
    exact hC n p
  obtain ⟨A, hA⟩ := hbound 1 one_pos
  have ha : ∀ n p : ℤ, w (n + p) / w p ≤ Real.exp (A + 1 * n.natAbs) := fun n p =>
    (Real.log_le_iff_le_exp (div_pos (hw _) (hw _))).1 (hA n p)
  refine ⟨hw, ⟨Real.exp (A + 1), fun n => ?_, fun n => ?_⟩, ?_⟩
  · have h := (div_le_iff₀ (hw n)).1 (ha 1 n)
    simpa only [Int.natAbs_one, Nat.cast_one, one_mul, add_comm (1 : ℤ) n] using h
  · have h := (div_le_iff₀ (hw (n + 1))).1 (ha (-1) (n + 1))
    simpa only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul,
      show -1 + (n + 1) = n by omega] using h
  let U : ℤ → ℝ := fun n => ⨆ p : ℤ, w (n + p) / w p
  have hratio : ∀ n p, w (n + p) / w p ≤ U n := by
    intro n p
    refine le_ciSup (f := fun i : ℤ => w (n + i) / w i) ?_ p
    refine ⟨Real.exp (A + 1 * n.natAbs), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ha n i
  have hu : ∀ n, 0 < U n := fun n =>
    (div_pos (hw _) (hw _)).trans_le (hratio n 0)
  have hlim : Tendsto (fun n : ℤ => Real.log (U n) / n.natAbs) cofinite (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε he => ?_
    obtain ⟨C, hC⟩ := hbound (ε/2) (half_pos he)
    have hlimC : Tendsto (fun n : ℤ => C / n.natAbs) cofinite (𝓝 0) :=
      tendsto_const_nhds.div_atTop natAbs_atTop
    filter_upwards [hlimC.eventually_lt_const (half_pos he),
      natAbs_atTop.eventually_gt_atTop (0 : ℝ)] with n hn hn₀
    rw [div_lt_iff₀ hn₀] at hn
    have hub : Real.log (U n) ≤ C + ε / 2 * n.natAbs := by
      refine (Real.log_le_iff_le_exp (hu n)).2 (ciSup_le fun p => ?_)
      exact (Real.log_le_iff_le_exp (div_pos (hw _) (hw _))).1 (hC n p)
    have hlb := Real.log_le_log (div_pos (hw _) (hw _)) (hratio n 0)
    rw [add_zero, Real.log_div (hw _).ne' (hw _).ne'] at hlb
    have hrev := hC (-n) n
    rw [neg_add_cancel, Int.natAbs_neg, Real.log_div (hw _).ne' (hw _).ne'] at hrev
    rw [Real.dist_eq, sub_zero, abs_lt, lt_div_iff₀ hn₀, div_lt_iff₀ hn₀]
    constructor <;> linarith
  have h := (Real.continuous_exp.tendsto (0 : ℝ)).comp hlim
  rw [Real.exp_zero] at h
  change Tendsto (fun n : ℤ => U n ^ (n.natAbs : ℝ)⁻¹) cofinite (𝓝 1)
  exact h.congr fun n => by rw [Function.comp_apply, Real.rpow_def_of_pos (hu n), div_eq_mul_inv]

/-! ## Matching the required growth on the negative half-line -/

private lemma choose_scale {σ : ℕ → ℝ} (hσ : SPlus σ) :
    ∃ d : Scale, ∀ᶠ n : ℕ in atTop, Real.log (backward σ n) / g d n ≤ 1 / 500 := by
  classical
  have hb := log_root (bpos hσ) hσ.backward_root
  have hN : ∀ j : ℕ, ∃ N : ℕ, j + 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n → Real.log (backward σ n) / n ≤ q j / 1000 := by
    intro j
    obtain ⟨L, hL⟩ := eventually_atTop.1
      (hb.eventually_lt_const (div_pos (q_pos j) (by norm_num : (0 : ℝ) < 1000)))
    exact ⟨max (j + 3) L, le_max_left _ _,
      fun n hn => (hL n ((le_max_right _ _).trans hn)).le⟩
  choose N hsize hbound using hN
  have hlog : ∀ j, 0 < Real.log (N j) := fun j =>
    Real.log_pos (by exact_mod_cast (show 1 < N j by have := hsize j; omega))
  let d : Scale :=
    { η := fun j => min (1/4) (Real.log (N (j+1)))⁻¹
      pos := fun j => lt_min (by norm_num) (inv_pos.mpr (hlog _))
      small := fun j => min_le_left _ _ }
  refine ⟨d, ?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  have hnpos : 0 < n := by have := hsize 0; omega
  have hbracket : ∃ j, N j ≤ n ∧ n < N (j + 1) := by
    have h : ∃ j, n < N (j + 1) := ⟨n, by have := hsize (n+1); omega⟩
    refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
    rcases hk : Nat.find h with _ | k
    · exact hn
    · exact le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega))
  obtain ⟨j, hj, hj'⟩ := hbracket
  have hd : D (d.η j) n ≤ 2 := by
    have hη : d.η j ≤ (Real.log (N (j+1)))⁻¹ := min_le_right _ _
    have hle := mul_le_mul hη (log_mono_nat hj'.le) (Real.log_natCast_nonneg n)
      (inv_pos.mpr (hlog _)).le
    rw [inv_mul_cancel₀ (hlog _).ne'] at hle
    unfold D
    linarith
  have hq : q j / 2 ≤ h d n :=
    (div_le_div_of_nonneg_left (q_pos j).le (D_pos (d.pos j) n) hd).trans (term_le_h d n j)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hbn := (div_le_iff₀ hn').1 (hbound j n hj)
  rw [div_le_iff₀ (g_pos d hnpos), g]
  linarith [mul_le_mul_of_nonneg_left hq hn'.le]

private lemma log_increasing (d : Scale) {m n : ℕ} (hmn : m ≤ n) :
    h d m * Real.log m ≤ h d n * Real.log n := by
  unfold h
  rw [← tsum_mul_right, ← tsum_mul_right]
  refine ((h_sum d m).mul_right _).tsum_le_tsum ?_ ((h_sum d n).mul_right _)
  intro j
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (D_pos (d.pos j) m) (D_pos (d.pos j) n)]
  unfold D
  linarith [mul_le_mul_of_nonneg_left (log_mono_nat hmn) (q_pos j).le]

/-! ## Divergence from the first summand by Cauchy condensation -/

private lemma first_diverges (d : Scale) :
    ¬ Summable (fun n : ℕ => q 0 / (n * D (d.η 0) n)) := by
  let f : ℕ → ℝ := fun n => q 0 / (n * D (d.η 0) n)
  have hf : ∀ n, 0 ≤ f n := fun n =>
    div_nonneg (q_pos 0).le (mul_nonneg (Nat.cast_nonneg _) (D_pos (d.pos 0) n).le)
  have hanti : ∀ ⦃m n⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    refine div_le_div_of_nonneg_left (q_pos 0).le
      (mul_pos (by positivity) (D_pos (d.pos 0) m)) ?_
    exact mul_le_mul (by exact_mod_cast hmn) (D_mono (d.pos 0) hmn)
      (D_pos (d.pos 0) m).le (by positivity)
  intro hs
  have hc := (summable_condensed_iff_of_nonneg hf hanti).2 hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).1
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun k => ?_) (hc.mul_left 2)
  change 1 / ((k + 1 : ℕ) : ℝ) ≤ 2 * (2 ^ k * (q 0 / (((2 ^ k : ℕ) : ℝ) * D (d.η 0) (2 ^ k : ℕ))))
  have hden : D (d.η 0) (2 ^ k : ℕ) ≤ (k : ℝ) + 1 := by
    have hlog : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hη : d.η 0 * Real.log 2 ≤ 1 :=
      (mul_le_mul (d.small 0) hlog (Real.log_nonneg (by norm_num)) (by norm_num)).trans
        (by norm_num)
    unfold D
    push_cast
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / D (d.η 0) (2 ^ k : ℕ) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact one_div_le_one_div_of_le (D_pos (d.pos 0) _) hden
       _ = _ := by
          have hp := D_pos (d.pos 0) (2 ^ k)
          norm_num only [q, zero_add, pow_one, Nat.cast_pow, Nat.cast_ofNat] at hp ⊢
          field_simp

private lemma divergence (σ : ℕ → ℝ) (d : Scale) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      Real.log (weight σ d (-(n : ℤ))) / (n : ℝ) ^ 2) atTop atTop := by
  let f : ℕ → ℝ := fun n => g d n / (n : ℝ) ^ 2
  have hf : ∀ n, 0 ≤ f n := fun n => div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (h_pos d n).le) (sq_nonneg _)
  have hns : ¬Summable f := by
    intro hs
    apply first_diverges d
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (q_pos 0).le
      (mul_nonneg (Nat.cast_nonneg _) (D_pos (d.pos 0) n).le)) (fun n => ?_) hs
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hD := D_pos (d.pos 0) n
    calc q 0 / (n * D (d.η 0) n) = q 0 / D (d.η 0) n / n := by field_simp
         _ ≤ h d n / n := div_le_div_of_nonneg_right (term_le_h d n 0) hn'.le
         _ = f n := by unfold f g; field_simp
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).1 hns
  have hsuc : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  refine (ht.comp hsuc).congr fun N => ?_
  have hset : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext n; simp
  have hzero : f 0 = 0 := by simp [f]
  change (∑ n ∈ Finset.range (N + 1), f n) = _
  rw [hset, ← sub_zero (∑ n ∈ Finset.range (N + 1), f n), ← hzero,
    ← Finset.sum_range_one f, ← Finset.sum_Ico_eq_sub f (by omega : 1 ≤ N + 1)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [weight_neg σ d (Finset.mem_Ico.1 hn).1]

/-! ## Eventual log-concavity -/

/-- Only the first summand will have a nonzero correction `b`. -/
private def term (a c b x : ℝ) : ℝ := c * (x / D a x) - b * Real.log x

private def deriv₁ (a c b x : ℝ) : ℝ := c * ((D a x - a) / D a x ^ 2) - b / x

private def deriv₂ (a c b x : ℝ) : ℝ :=
  c * (a * (2*a - D a x) / (x * D a x ^ 3)) + b / x ^ 2

private lemma D_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (D a) (a / x) x := by
  rw [div_eq_mul_inv]
  exact ((Real.hasDerivAt_log hx.ne').const_mul a).const_add 1

private lemma term_deriv (a c b : ℝ) {x : ℝ} (hx : 0 < x) (hd : 0 < D a x) :
    HasDerivAt (term a c b) (deriv₁ a c b x) x := by
  have h := ((hasDerivAt_id' x).div (D_deriv a hx) hd.ne').const_mul c
  refine (h.sub ((Real.hasDerivAt_log hx.ne').const_mul b)).congr_deriv ?_
  unfold deriv₁
  field_simp

private lemma term_deriv₂ (a c b : ℝ) {x : ℝ} (hx : 0 < x) (hd : 0 < D a x) :
    HasDerivAt (deriv₁ a c b) (deriv₂ a c b x) x := by
  have hD := D_deriv a hx
  have h := ((hD.sub_const a).div (hD.pow 2) (pow_ne_zero 2 hd.ne')).const_mul c
  have hb := (hasDerivAt_const x b).div (hasDerivAt_id' x) hx.ne'
  refine (h.sub hb).congr_deriv ?_
  unfold deriv₂
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

private lemma term_concave {a c b R : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4) (hc : 0 < c)
    (hR : 1 ≤ R) (hbound : ∀ x ≥ R, 2 * b * D a x ^ 2 ≤ c * a * x) :
    ConcaveOn ℝ (Set.Ici R) (term a c b) := by
  have hx : ∀ x ∈ Set.Ici R, 0 < x := fun _ h => zero_lt_one.trans_le (hR.trans h)
  have hD : ∀ x ∈ Set.Ici R, 1 ≤ D a x :=
    fun _ h => le_add_of_nonneg_right (mul_nonneg ha.le (Real.log_nonneg (hR.trans h)))
  have hd : ∀ x ∈ Set.Ici R, 0 < D a x := fun x h => zero_lt_one.trans_le (hD x h)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := deriv₁ a c b) (f'' := deriv₂ a c b)
    (convex_Ici R) (fun x h => (term_deriv _ _ _ (hx x h) (hd x h)).continuousAt.continuousWithinAt)
    (fun x h => (term_deriv _ _ _ (hx x (interior_subset h))
      (hd x (interior_subset h))).hasDerivWithinAt)
    (fun x h => (term_deriv₂ _ _ _ (hx x (interior_subset h))
      (hd x (interior_subset h))).hasDerivWithinAt) ?_
  intro x h
  have hxr : R ≤ x := interior_subset h
  have hx₀ := hx x hxr
  have hd₀ := hd x hxr
  have hp : 2 * a - D a x ≤ -(D a x)/2 := by linarith [hD x hxr]
  have hu := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ c * a * x)
  have hv := mul_le_mul_of_nonneg_right (hbound x hxr) hd₀.le
  unfold deriv₂
  field_simp
  linarith

private lemma D_sq_lim (a : ℝ) :
    Tendsto (fun x : ℝ => D a x ^ 2 / x) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h₃ : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero
  have h := (h₁.add (h₂.const_mul (2*a))).add (h₃.const_mul (a^2))
  simp only [mul_zero, add_zero] at h
  refine h.congr fun x => ?_
  unfold D
  ring

private def corrected (d : Scale) (j : ℕ) := term (d.η j) (q j) (if j = 0 then 2 else 0)

/-- A common half-line works for all summands. For the first one, the negative
second derivative of the uncorrected term eventually dominates `2/x²`. -/
private lemma corrected_concave (d : Scale) :
    ∃ R : ℝ, ∀ j, ConcaveOn ℝ (Set.Ici R) (corrected d j) := by
  have hlim := (D_sq_lim (d.η 0)).eventually_lt_const
    (div_pos (mul_pos (q_pos 0) (d.pos 0)) (by norm_num : (0 : ℝ) < 4))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.and (eventually_ge_atTop 1))
  have hR₀ := (hR R le_rfl).2
  refine ⟨R, fun j => term_concave (d.pos j) (d.small j) (q_pos j) hR₀ ?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le (hR₀.trans hx)
  split_ifs with hj
  · subst j
    have h := (hR x hx).1
    rw [div_lt_div_iff₀ hx₀ (by norm_num)] at h
    linarith
  · rw [mul_zero, zero_mul]
    exact (mul_pos (mul_pos (q_pos j) (d.pos j)) hx₀).le

private lemma corrected_sum (d : Scale) (n : ℕ) :
    HasSum (fun j => corrected d j n) (g d n - 2 * Real.log n) := by
  have h := ((h_sum d n).hasSum.mul_left (n : ℝ)).sub
    (hasSum_ite_eq (0 : ℕ) (2 * Real.log n))
  refine h.congr_fun fun j => ?_
  unfold corrected term
  rw [mul_div_left_comm]
  split <;> simp

private lemma log_midpoint (d : Scale) :
    ∀ᶠ n : ℕ in atTop,
      (g d n - 2 * Real.log n) + (g d (n + 2) - 2 * Real.log (n + 2 : ℕ)) ≤
        2 * (g d (n + 1) - 2 * Real.log (n + 1 : ℕ)) := by
  obtain ⟨R, hR⟩ := corrected_concave d
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R] with n hn
  refine hasSum_le (fun j => ?_) ((corrected_sum d n).add (corrected_sum d (n + 2)))
    ((corrected_sum d (n + 1)).mul_left 2)
  have h : (n : ℝ) ∈ Set.Ici R := hn
  have h' : (n : ℝ) + 2 ∈ Set.Ici R := by rw [Set.mem_Ici]; linarith
  have hj := (hR j).2 h h' (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)
  simp only [smul_eq_mul] at hj
  rw [show (1:ℝ)/2 * n + 1/2 * (n + 2) = n + 1 by ring] at hj
  push_cast
  linarith

private lemma log_concavity (σ : ℕ → ℝ) (d : Scale) :
    let f := fun n : ℕ => weight σ d (-(n : ℤ)) / (n : ℝ) ^ (2 : ℝ)
    ∀ᶠ n in atTop, f n * f (n + 2) ≤ f (n + 1) ^ 2 := by
  let f := fun n : ℕ => weight σ d (-(n : ℤ)) / (n : ℝ) ^ (2 : ℝ)
  have hf : ∀ n : ℕ, 0 < n → 0 < f n := by
    intro n hn
    unfold f
    rw [Real.rpow_two, weight, ite_eq_left (by omega)]
    positivity
  have he : ∀ n : ℕ, 0 < n → Real.log (f n) = g d n - 2 * Real.log n := by
    intro n hn
    have hpos : 0 < weight σ d (-(n : ℤ)) := by
      rw [weight, ite_eq_left (by omega)]
      exact Real.exp_pos _
    unfold f
    rw [Real.rpow_two, Real.log_div hpos.ne' (by positivity), weight_neg σ d hn, Real.log_pow]
    norm_num
  filter_upwards [log_midpoint d, eventually_gt_atTop (0 : ℕ)] with n h hn
  have hn₁ : 0 < n + 1 := by omega
  have hn₂ : 0 < n + 2 := by omega
  change f n * f (n + 2) ≤ f (n + 1) ^ 2
  rw [← Real.log_le_log_iff (mul_pos (hf n hn) (hf _ hn₂)) (pow_pos (hf _ hn₁) _),
    Real.log_mul (hf n hn).ne' (hf _ hn₂).ne', Real.log_pow, he _ hn, he _ hn₂, he _ hn₁,
    Nat.cast_ofNat]
  exact h

end Extension

open Extension in
/-- A direct construction for Esterle and Volberg, Proposition 6.2.
Every weight in `S⁺` admits a bilateral extension satisfying all four growth conditions. -/
theorem ev62 (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ ω : ℤ → ℝ, S ω ∧ Conditions58 ω ∧ plus ω = σ := by
  obtain ⟨d, hd⟩ := choose_scale hσ
  refine ⟨weight σ d, weight_S hσ d, ?_, weight_plus σ d⟩
  refine ⟨divergence σ d, ⟨1, one_pos, ?_⟩, ⟨2, by norm_num, log_concavity σ d⟩,
    ⟨1/500, by norm_num, ?_⟩⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have haux : ∀ m : ℕ, 0 < m →
        Real.log (weight σ d (-(m : ℤ))) / m * Real.log m ^ (1 : ℝ) = h d m * Real.log m := by
      intro m hm
      rw [Real.rpow_one, weight_neg σ d hm, g, mul_div_cancel_left₀ _ (by positivity)]
    rw [haux n hn, haux (n+1) (by omega)]
    exact log_increasing d (Nat.le_succ _)
  · filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
    rw [weight_plus, weight_neg σ d hn₀]
    exact hn

/-- Corollary 6 using only the representation assertion of Theorem 5.8 as external input. -/
theorem corollary_of_EV58 (representation : EV58) (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧
      ∃ N : Submodule ℂ H, IsClosed (N : Set H) ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ZeroFree σ N ∧
        ∃ hi : ∀ x ∈ N, Z x ∈ N, Module.rank ℂ (N ⧸ zRange Z N hi) = 1 :=
  corollary_of_EV ev62 representation σ hσ

end TI.Hardy

#print axioms TI.Hardy.ev62
#print axioms TI.Hardy.corollary_of_EV58
