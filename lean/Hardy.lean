module

public import Extensions

@[expose] public section

/-!
# Weighted Hardy spaces

Coefficient form of Corollary 6. The two statements `EV62` and `EV58` of Esterle and
Volberg (2002) enter the intermediate implication `corollary_of_EV`. The module
`HardyExtension` proves `EV62` by direct construction. Its result `corollary_of_EV58`
therefore retains only the representation statement `EV58` as an external hypothesis.

In weighted coordinates the vector `x` has entries `σ n * a n`, where `a n` is the Taylor
coefficient of order `n`. The negative entries vanish. This puts the coefficient space inside
the same bilateral `ℓ²` used by `TI.lp_translation_action`.
-/

open scoped ENNReal
open Filter Topology
noncomputable section

namespace TI.Hardy

/-! ## Weight classes in Sections 2, 3 and 5 of Esterle and Volberg -/

/-- The backward ratio supremum of a one-sided weight. -/
def backward (σ : ℕ → ℝ) (n : ℕ) : ℝ := ⨆ p : ℕ, σ p / σ (n + p)

/-- The class `S⁺` of (2.1)–(2.2). -/
structure SPlus (σ : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < σ n
  adjacent : ∃ C : ℝ, (∀ n, σ (n + 1) ≤ C * σ n) ∧ ∀ n, σ n ≤ C * σ (n + 1)
  backward_root : Tendsto (fun n : ℕ => backward σ n ^ (n : ℝ)⁻¹) atTop (𝓝 1)
  forward_root : Tendsto (fun n : ℕ =>
    (⨆ p : ℕ, σ (n + p) / σ p) ^ (n : ℝ)⁻¹) atTop (𝓝 1)

/-- The bilateral class `S` of (3.1)–(3.2). The cofinite filter means `|n| → ∞`. -/
structure S (ω : ℤ → ℝ) : Prop where
  pos : ∀ n, 0 < ω n
  adjacent : ∃ C : ℝ, (∀ n, ω (n + 1) ≤ C * ω n) ∧ ∀ n, ω n ≤ C * ω (n + 1)
  root : Tendsto (fun n : ℤ =>
    (⨆ p : ℤ, ω (n + p) / ω p) ^ (n.natAbs : ℝ)⁻¹) cofinite (𝓝 1)

/-- Restriction of a bilateral weight to nonnegative integers. -/
def plus (ω : ℤ → ℝ) (n : ℕ) : ℝ := ω n

/-- Four extra hypotheses in Theorem 5.8. The strict limsup bound is written as an
eventual bound by some `r < 1/200`. All asymptotic assertions disregard finitely many terms. -/
structure Conditions58 (ω : ℤ → ℝ) : Prop where
  divergence : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
    Real.log (ω (-(n : ℤ))) / (n : ℝ) ^ 2) atTop atTop
  increasing : ∃ A : ℝ, 0 < A ∧
    let f := fun n : ℕ => Real.log (ω (-(n : ℤ))) / n * Real.log n ^ A
    ∀ᶠ n in atTop, f n ≤ f (n + 1)
  logConcave : ∃ α : ℝ, 3 / 2 < α ∧
    let f := fun n : ℕ => ω (-(n : ℤ)) / (n : ℝ) ^ α
    ∀ᶠ n in atTop, f n * f (n + 2) ≤ f (n + 1) ^ 2
  growth : ∃ r : ℝ, r < 1 / 200 ∧
    ∀ᶠ n : ℕ in atTop, Real.log (backward (plus ω) n) / Real.log (ω (-(n : ℤ))) ≤ r

/-- The ratio suprema in `S⁺` are genuine finite suprema for every lag. -/
theorem SPlus.ratios_bounded {σ : ℕ → ℝ} (hσ : SPlus σ) (n : ℕ) :
    BddAbove (Set.range fun p : ℕ => σ p / σ (n + p)) ∧
    BddAbove (Set.range fun p : ℕ => σ (n + p) / σ p) := by
  obtain ⟨C, h₁, h₂⟩ := hσ.adjacent
  have hC : 0 ≤ C := by
    have h := h₁ 0
    have hpos := hσ.pos (0 + 1)
    exact nonneg_of_mul_nonneg_left (hpos.le.trans h) (hσ.pos _)
  have hb : ∀ m p : ℕ, σ p ≤ C ^ m * σ (m + p) ∧ σ (m + p) ≤ C ^ m * σ p := by
    intro m p
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add, Nat.succ_eq_add_one, pow_succ]
      constructor
      · rw [mul_assoc]
        exact ih.1.trans (mul_le_mul_of_nonneg_left (h₂ _) (pow_nonneg hC _))
      · rw [mul_comm (C ^ m), mul_assoc]
        exact (h₁ _).trans (mul_le_mul_of_nonneg_left ih.2 hC)
  refine ⟨⟨C ^ n, ?_⟩, ⟨C ^ n, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact (div_le_iff₀ (hσ.pos _)).2 (hb n p).1
  · rintro _ ⟨p, rfl⟩
    exact (div_le_iff₀ (hσ.pos _)).2 (hb n p).2

/-- The bilateral ratio supremum in (3.2) is finite at every integer lag. -/
theorem S.ratios_bounded {ω : ℤ → ℝ} (hω : S ω) (n : ℤ) :
    BddAbove (Set.range fun p : ℤ => ω (n + p) / ω p) := by
  obtain ⟨C, h₁, h₂⟩ := hω.adjacent
  have h₁' : ∀ m, ω (m + 1) ≤ max C 1 * ω m := fun m =>
    (h₁ m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω.pos _).le)
  have h₂' : ∀ m, ω m ≤ max C 1 * ω (m + 1) := fun m =>
    (h₂ m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hω.pos _).le)
  refine ⟨max C 1 ^ n.natAbs, ?_⟩
  rintro _ ⟨p, rfl⟩
  rw [div_le_iff₀ (hω.pos p), add_comm n]
  exact ratio_int (le_max_right _ _) h₁' h₂' n p

/-- The unweighted coefficient space belongs to the class in Problem 3. -/
theorem sPlus_one : SPlus (fun _ => 1) where
  pos _ := one_pos
  adjacent := ⟨1, fun _ => by simp, fun _ => by simp⟩
  backward_root := by simp [backward]
  forward_root := by simp

/-! ## The coefficient space and multiplication by z -/

/-- The closed subspace of nonnegative support in the bilateral model. -/
def positive : Submodule ℂ (Lp 2) :=
  ⨅ n : {n : ℤ // n < 0}, LinearMap.ker (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n.1 : Lp 2 →ₗ[ℂ] ℂ)

abbrev H := ↥positive

theorem positive_closed : IsClosed (positive : Set (Lp 2)) :=
  isClosed_iInf_ker fun n : {n : ℤ // n < 0} => lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n.1

theorem mem_positive (x : Lp 2) : x ∈ positive ↔ ∀ n : ℤ, n < 0 → x n = 0 := by
  simp only [positive, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
  rfl

/-- The Taylor coefficients represented by `x`. -/
def coeff (σ : ℕ → ℝ) (x : H) (n : ℕ) : ℂ := x.val n / (σ n : ℂ)

private lemma outside_nat {n : ℤ} (hn : n ∉ Set.range Int.ofNat) : n < 0 :=
  lt_of_not_ge fun h => hn ⟨n.toNat, Int.toNat_of_nonneg h⟩

/-- The weighted square sum of the represented coefficients is the square of the norm. -/
theorem coeff_hasSum {σ : ℕ → ℝ} (hσ : ∀ n, 0 < σ n) (x : H) :
    HasSum (fun n : ℕ => ‖coeff σ x n‖ ^ 2 * σ n ^ 2) (‖x‖ ^ 2) := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hx : HasSum (fun n : ℤ => ‖x.val n‖ ^ 2) (‖x‖ ^ 2) := by
    have h := ((memℓp_gen_iff h2).1 x.val.memℓp).hasSum_iff.2
      (lp.norm_rpow_eq_tsum h2 x.val).symm
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using! h
  have h := (Int.ofNat_injective.hasSum_iff (f := fun n : ℤ => ‖x.val n‖ ^ 2)
    (fun n hn => by rw [(mem_positive _).1 x.property n (outside_nat hn)]; simp)).2 hx
  refine h.congr_fun fun n => ?_
  change ‖x.val n / (σ n : ℂ)‖ ^ 2 * σ n ^ 2 = ‖x.val n‖ ^ 2
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hσ n).le, ← mul_pow,
    div_mul_cancel₀ _ (hσ n).ne']

/-- Every coefficient sequence with finite weighted square sum is represented. -/
theorem exists_coeff {σ : ℕ → ℝ} (hσ : ∀ n, 0 < σ n) (a : ℕ → ℂ)
    (ha : Summable (fun n : ℕ => ‖a n‖ ^ 2 * σ n ^ 2)) :
    ∃ x : H, ∀ n, coeff σ x n = a n := by
  let f : ℤ → ℂ := fun n => if 0 ≤ n then a n.toNat * (σ n.toNat : ℂ) else 0
  have hf : ∀ n : ℕ, f n = a n * (σ n : ℂ) := by
    intro n
    simp [f]
  have hneg : ∀ n : ℤ, n < 0 → f n = 0 := fun n hn => ite_eq_right (not_le.mpr hn)
  have hs : Summable (fun n : ℤ => ‖f n‖ ^ 2) := by
    refine (Int.ofNat_injective.summable_iff
      (fun n hn => by rw [hneg n (outside_nat hn)]; simp)).1 ?_
    refine ha.congr fun n => ?_
    change ‖a n‖ ^ 2 * σ n ^ 2 = ‖f n‖ ^ 2
    rw [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ n).le, mul_pow]
  have hm : Memℓp (E := fun _ : ℤ => ℂ) f 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
  refine ⟨⟨⟨f, hm⟩, (mem_positive _).2 hneg⟩, fun n => ?_⟩
  change f n / (σ n : ℂ) = a n
  rw [hf, mul_div_cancel_right₀ _ (by exact_mod_cast (hσ n).ne' : (σ n : ℂ) ≠ 0)]

/-- The Taylor series converges absolutely throughout the open unit disc. -/
theorem coeff_summable {σ : ℕ → ℝ} (hσ : SPlus σ) (x : H) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖coeff σ x n * z ^ n‖) := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hz
  have hr := (norm_nonneg z).trans hr₁.le
  have hlim := (hσ.backward_root.mul_const ‖z‖).eventually_lt_const
    (by rwa [one_mul] : 1 * ‖z‖ < r)
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hr hr₂).mul_left (‖x‖ / σ 0)) ?_
  filter_upwards [hlim, eventually_ne_atTop (0 : ℕ)] with n hn hn₀
  have hσ₀ := hσ.pos 0
  have hσn := hσ.pos n
  have hratio : σ 0 / σ n ≤ backward σ n := by
    simpa only [Nat.add_zero, backward] using! le_ciSup (hσ.ratios_bounded n).1 0
  have hb : 0 ≤ backward σ n := (div_nonneg hσ₀.le hσn.le).trans hratio
  have hpow : σ 0 / σ n * ‖z‖ ^ n ≤ r ^ n := by
    refine (mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ ‖z‖ ^ n)).trans ?_
    have h : (backward σ n ^ (n : ℝ)⁻¹ * ‖z‖) ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (by positivity) hn.le n
    rwa [mul_pow, Real.rpow_inv_natCast_pow hb hn₀] at h
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, coeff, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hσn.le, norm_pow]
  calc ‖x.val n‖ / σ n * ‖z‖ ^ n ≤ ‖x‖ / σ n * ‖z‖ ^ n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) x.val n) hσn.le
       _ = ‖x‖ / σ 0 * (σ 0 / σ n * ‖z‖ ^ n) := by field_simp
       _ ≤ ‖x‖ / σ 0 * r ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- No point of the open disc is a common zero. Each witness is a convergent series
with a nonzero sum. -/
def ZeroFree (σ : ℕ → ℝ) (N : Submodule ℂ H) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → ∃ x ∈ N, ∃ v : ℂ, v ≠ 0 ∧
    HasSum (fun n : ℕ => coeff σ x n * z ^ n) v

/-- Multiplication by the coordinate function on the disc. -/
def IsZ (σ : ℕ → ℝ) (Z : H →L[ℂ] H) : Prop :=
  ∀ x, coeff σ (Z x) 0 = 0 ∧ ∀ n, coeff σ (Z x) (n + 1) = coeff σ x n

/-- The function on the open disc represented by a coefficient vector. -/
def eval (σ : ℕ → ℝ) (x : H) (z : ℂ) : ℂ := ∑' n : ℕ, coeff σ x n * z ^ n

/-- Uniform domination on each smaller disc gives analyticity. -/
theorem analyticAt_eval {σ : ℕ → ℝ} (hσ : SPlus σ) (x : H) (z : ℂ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (eval σ x) z := by
  obtain ⟨r, hr, hr'⟩ := exists_between hz
  have hr₀ := (norm_nonneg z).trans hr.le
  have hrℂ : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀]
  have hsum := coeff_summable hσ x (r : ℂ) (by rwa [hrℂ])
  have hd : DifferentiableOn ℂ (eval σ x) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n t => coeff σ x n * t ^ n) hsum (fun n => by fun_prop)
      Metric.isOpen_ball (fun n t ht => ?_)
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hrℂ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht.le _) (norm_nonneg _)
  exact hd.analyticOnNhd Metric.isOpen_ball z (by rwa [Metric.mem_ball, dist_zero_right])

/-- The coefficient shift acts on the represented functions by multiplication by z. -/
theorem z_evaluation {σ : ℕ → ℝ} (hσ : SPlus σ) {Z : H →L[ℂ] H} (hZ : IsZ σ Z)
    (x : H) (z : ℂ) (hz : ‖z‖ < 1) : eval σ (Z x) z = z * eval σ x z := by
  unfold eval
  rw [(Summable.of_norm (coeff_summable hσ (Z x) z hz)).tsum_eq_zero_add,
    (hZ x).1, zero_mul, zero_add, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [(hZ x).2 n, pow_succ]
  ring

/-- The image of `N` under multiplication by z, regarded as a subspace of `N`. -/
def zRange (Z : H →L[ℂ] H) (N : Submodule ℂ H) (hi : ∀ x ∈ N, Z x ∈ N) :
    Submodule ℂ N :=
  LinearMap.range (Z.toLinearMap.restrict hi)

/-- The bilateral translation formula on weighted coefficients. -/
def Translates (ω : ℤ → ℝ) (T : ℤ → Lp 2 →L[ℂ] Lp 2) : Prop :=
  ∀ k x n, T k x n / (ω n : ℂ) = x (n - k) / (ω (n - k) : ℂ)

/-- Restricting a forward translation gives multiplication by z. -/
theorem exists_z {ω : ℤ → ℝ} (hw : ∀ n, 0 < ω n)
    {T : ℤ → Lp 2 →L[ℂ] Lp 2} (hT : Translates ω T) :
    ∃ Z : H →L[ℂ] H, IsZ (plus ω) Z := by
  have hω : ∀ n, (ω n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hw n).ne'
  have hinv : ∀ x ∈ positive, T 1 x ∈ positive := by
    intro x hx
    rw [mem_positive] at hx ⊢
    intro n hn
    apply (div_left_inj₀ (hω n)).mp
    rw [hT, hx _ (by omega), zero_div, zero_div]
  refine ⟨(T 1).restrict hinv, fun x => ⟨?_, fun n => ?_⟩⟩
  · change T 1 x.val 0 / (ω 0 : ℂ) = 0
    rw [hT, (mem_positive _).mp x.property _ (by norm_num), zero_div]
  · change T 1 x.val ((n + 1 : ℕ) : ℤ) / (ω ((n + 1 : ℕ) : ℤ) : ℂ) =
      x.val n / (ω n : ℂ)
    rw [hT, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Closed linear span of all nonpositive shifts of the coefficient sequences of `N`. -/
def generated (T : ℤ → Lp 2 →L[ℂ] Lp 2) (N : Submodule ℂ H) : Submodule ℂ (Lp 2) :=
  (Submodule.span ℂ {y | ∃ k : ℤ, k ≤ 0 ∧ ∃ x ∈ N, T k x.val = y}).topologicalClosure

/-- If the generated bilateral invariant space is nontrivial, its one-sided generator
is nontrivial. If the generator were all of `H`, translates of its constant term alone
would give all coordinate vectors. -/
theorem nontrivial_generator {ω : ℤ → ℝ} (hw : ∀ n, 0 < ω n)
    {T : ℤ → Lp 2 →L[ℂ] Lp 2} (hT : Translates ω T) (h0 : T 0 = ContinuousLinearMap.id ℂ _)
    {M : Submodule ℂ (Lp 2)} (hMc : IsClosed (M : Set (Lp 2))) (hM₀ : M ≠ ⊥) (hM₁ : M ≠ ⊤)
    (hMi : ∀ k, T k '' (M : Set (Lp 2)) = M) {N : Submodule ℂ H} (hgen : M = generated T N) :
    N ≠ ⊥ ∧ N ≠ ⊤ := by
  constructor
  · intro hN
    apply hM₀
    rw [hgen, generated, eq_bot_iff]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨k, _, x, hx, rfl⟩
      rw [hN, Submodule.mem_bot] at hx
      subst x
      change T k 0 ∈ (⊥ : Submodule ℂ (Lp 2))
      rw [map_zero]
      exact Submodule.zero_mem _
    · exact isClosed_singleton
  · intro hN
    have hω : ∀ n, (ω n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hw n).ne'
    have hsingle : ∀ (j : ℤ) (c : ℂ), (lp.single 2 j c : Lp 2) ∈ M := by
      intro j c
      let a : Lp 2 := lp.single 2 0 (c / (ω j : ℂ) * (ω 0 : ℂ))
      have ha : a ∈ positive :=
        (mem_positive a).2 fun n hn => lp.single_apply_ne _ _ _ hn.ne
      have haM : a ∈ M := by
        rw [hgen, generated]
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
        exact ⟨0, le_rfl, ⟨a, ha⟩, by rw [hN]; exact Submodule.mem_top, by rw [h0]; rfl⟩
      change (lp.single 2 j c : Lp 2) ∈ (M : Set (Lp 2))
      rw [← hMi j]
      refine ⟨a, haM, ?_⟩
      apply lp.ext
      funext n
      apply (div_left_inj₀ (hω n)).mp
      rw [hT]
      by_cases hn : n = j
      · subst n
        rw [sub_self, lp.single_apply_self, lp.single_apply_self, mul_div_cancel_right₀ _ (hω 0)]
      · unfold a
        rw [lp.single_apply_ne _ _ _ (sub_ne_zero.mpr hn), lp.single_apply_ne _ _ _ hn,
          zero_div, zero_div]
    apply hM₁
    rw [eq_top_iff]
    intro x _
    refine hMc.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
      (Eventually.of_forall fun s => ?_)
    exact Submodule.sum_mem _ fun j _ => hsingle j (x j)

/-! ## Two statements of Esterle and Volberg (2002) -/

/-- Proposition 6.2, p. 217. The proof `TI.Hardy.ev62` is in `HardyExtension`. -/
def EV62 : Prop :=
  ∀ σ : ℕ → ℝ, SPlus σ → ∃ ω : ℤ → ℝ, S ω ∧ Conditions58 ω ∧ plus ω = σ

/-- Last assertion of Theorem 5.8, p. 214, as an external hypothesis.
This assertion does not specify whether `N` is proper. -/
def EV58 : Prop :=
  ∀ ω : ℤ → ℝ, S ω → Conditions58 ω →
    ∀ T : ℤ → Lp 2 →L[ℂ] Lp 2, Translates ω T →
    ∀ Z : H →L[ℂ] H, IsZ (plus ω) Z →
    ∀ M : Submodule ℂ (Lp 2), IsClosed (M : Set (Lp 2)) → M ≠ ⊥ → M ≠ ⊤ →
      T 1 '' (M : Set (Lp 2)) = M →
      ∃ N : Submodule ℂ H, IsClosed (N : Set H) ∧ ZeroFree (plus ω) N ∧
        (∃ hi : ∀ x ∈ N, Z x ∈ N, Module.rank ℂ (N ⧸ zRange Z N hi) = 1) ∧
        M = generated T N

/-- Intermediate deduction of Corollary 6 from the two stated inputs. The bilateral subspace is obtained
from Corollary 2. Nontriviality of the one-sided subspace follows from the closed-span identity. -/
theorem corollary_of_EV (extension : EV62) (representation : EV58)
    (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧
      ∃ N : Submodule ℂ H, IsClosed (N : Set H) ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ZeroFree σ N ∧
        ∃ hi : ∀ x ∈ N, Z x ∈ N, Module.rank ℂ (N ⧸ zRange Z N hi) = 1 := by
  obtain ⟨ω, hw, h58, rfl⟩ := extension σ hσ
  obtain ⟨C, h1, h2⟩ := hw.adjacent
  obtain ⟨T, hT, h0, _, M, hMc, hM₀, hM₁, hMi⟩ := lp_translation_action 2 ω hw.pos C h1 h2
  obtain ⟨Z, hZ⟩ := exists_z hw.pos hT
  obtain ⟨N, hNc, hfree, hindex, hgen⟩ :=
    representation ω hw h58 T hT Z hZ M hMc hM₀ hM₁ (hMi 1)
  obtain ⟨hN₀, hN₁⟩ := nontrivial_generator hw.pos hT h0 hMc hM₀ hM₁ hMi hgen
  exact ⟨Z, hZ, N, hNc, hN₀, hN₁, hfree, hindex⟩

end TI.Hardy

#print axioms TI.Hardy.SPlus.ratios_bounded
#print axioms TI.Hardy.S.ratios_bounded
#print axioms TI.Hardy.sPlus_one
#print axioms TI.Hardy.positive_closed
#print axioms TI.Hardy.coeff_hasSum
#print axioms TI.Hardy.exists_coeff
#print axioms TI.Hardy.coeff_summable
#print axioms TI.Hardy.analyticAt_eval
#print axioms TI.Hardy.z_evaluation
#print axioms TI.Hardy.mem_positive
#print axioms TI.Hardy.exists_z
#print axioms TI.Hardy.nontrivial_generator
#print axioms TI.Hardy.corollary_of_EV
