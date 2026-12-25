module

public import Mathlib

@[expose] public section

/-!
# The one-sided decay obstruction

We parametrize the circle in Remark 14 by `t / (2π)`. The product formula,
the open set of zeros and the reduction to the continuous-density case of
Cartwright–Levinson use the normalized Haar measure on this circle.
-/

noncomputable section

open Filter Finset Topology

namespace TI

/-- The absolutely convergent Fourier series with positive exponent convention. -/
def circleSeries (f : ℤ → ℂ) (t : UnitAddCircle) : ℂ :=
  ∑' n, AddCircle.fourier n t * f n

lemma continuous_circleSeries {f : ℤ → ℂ} (hf : Summable f) :
    Continuous (circleSeries f) := by
  apply continuous_tsum (fun n ↦ (AddCircle.fourier n).continuous.mul continuous_const) hf.norm
  intro n t
  simp

lemma circleSeries_coeff {f : ℤ → ℂ} (hf : Summable f) :
    AddCircle.fourierCoeff (circleSeries f) = f :=
  AddCircle.fourierCoeff_tsum_fourier_smul hf.norm

lemma circleSeries_eq_zero_iff {f : ℤ → ℂ} (hf : Summable f) :
    circleSeries f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [← circleSeries_coeff hf, h]
    ext n
    simp [AddCircle.fourierCoeff]
  · rintro rfl
    ext t
    simp [circleSeries]

lemma circleSeries_reverse (y : ℤ → ℂ) (t : UnitAddCircle) :
    circleSeries (fun n ↦ y (-n)) t = ∑' n, AddCircle.fourier (-n) t * y n := by
  unfold circleSeries
  rw [← (Equiv.neg ℤ).tsum_eq]
  simp

/-- Absolute summability permits grouping the double series by frequency `k = n - j`. -/
theorem circleSeries_product {f y : ℤ → ℂ} (hf : Summable f) (hy : Summable y) :
    Summable (fun k ↦ ∑' n, f n * y (n - k)) ∧
    circleSeries f * circleSeries (fun n ↦ y (-n)) =
      circleSeries (fun k ↦ ∑' n, f n * y (n - k)) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2, p.2 - p.1)
      invFun := fun p ↦ (p.1 - p.2, p.1)
      left_inv := by rintro ⟨k,n⟩; simp
      right_inv := by rintro ⟨n,j⟩; simp }
  constructor
  · exact (e.summable_iff.mpr (summable_mul_of_summable_norm hf.norm hy.norm)).prod
  funext t
  have hF : Summable (fun n ↦ ‖AddCircle.fourier n t * f n‖) := by
    simpa [norm_mul] using hf.norm
  have hY : Summable (fun n ↦ ‖AddCircle.fourier (-n) t * y n‖) := by
    simpa [norm_mul] using hy.norm
  rw [Pi.mul_apply, circleSeries_reverse]
  unfold circleSeries
  rw [tsum_mul_tsum_of_summable_norm hF hY, ← e.tsum_eq]
  refine (e.summable_iff.mpr (summable_mul_of_summable_norm hF hY)).tsum_prod.trans ?_
  refine tsum_congr fun k ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  change AddCircle.fourier n t * f n * (AddCircle.fourier (-(n - k)) t * y (n - k)) = _
  rw [mul_mul_mul_comm, ← AddCircle.fourier_add, show n + -(n - k) = k by abel]

/-- With the negative exponent convention for `y`, the coefficient of order
`-m` is precisely the bilinear correlation of lag `m`. -/
theorem circleSeries_product_coeff {f y : ℤ → ℂ} (hf : Summable f) (hy : Summable y)
    (m : ℤ) :
    AddCircle.fourierCoeff (circleSeries f * circleSeries (fun n ↦ y (-n))) (-m) =
      ∑' n, f n * y (n + m) := by
  obtain ⟨hs, h⟩ := circleSeries_product hf hy
  simp only [h, circleSeries_coeff hs, sub_neg_eq_add]

/-- Vanishing of every correlation forces an open arc of zeros of the second series. -/
theorem circleSeries_open_gap {f y : ℤ → ℂ} (hf : Summable f) (hy : Summable y)
    (hf0 : f ≠ 0) (hcorr : ∀ m : ℤ, HasSum (fun n ↦ f n * y (n + m)) 0) :
    ∃ U : Set UnitAddCircle, IsOpen U ∧ U.Nonempty ∧
      ∀ t ∈ U, circleSeries (fun n ↦ y (-n)) t = 0 := by
  obtain ⟨hs, h⟩ := circleSeries_product hf hy
  have hz : circleSeries f * circleSeries (fun n ↦ y (-n)) = 0 := by
    rw [h, circleSeries_eq_zero_iff hs]
    funext k
    simpa [sub_eq_add_neg] using (hcorr (-k)).tsum_eq
  refine ⟨Function.support (circleSeries f),
    isOpen_ne_fun (continuous_circleSeries hf) continuous_const,
    Function.support_nonempty_iff.mpr ((circleSeries_eq_zero_iff hf).not.mpr hf0), ?_⟩
  intro t ht
  exact (mul_eq_zero.mp (congrFun hz t)).resolve_left ht

/-- Continuous-density specialization of the Cartwright–Levinson theorem.
The closure of the nonzero set of a continuous density is the support of the
corresponding complex measure. This hypothesis involves no correlation pair. -/
def CartwrightLevinsonDensity : Prop :=
  ∀ (Y : UnitAddCircle → ℂ), Continuous Y →
    ∀ (b : ℕ → ℝ), (∀ n ≥ 1, 0 < b n) → MonotoneOn b (Set.Ici 1) →
    Tendsto (fun N ↦ ∑ n ∈ Icc 1 N, b n / (n : ℝ)^2) atTop atTop →
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖AddCircle.fourierCoeff Y (-(n : ℤ))‖ ≤ C * Real.exp (-b n)) →
    Y = 0 ∨ Dense (Function.support Y)

/-- Changing the logarithmic weight by a constant does not affect divergence. -/
lemma normalized_log_diverges {ρ : ℕ → ℝ} (hρ : ∀ n ≥ 1, 0 < ρ n)
    (hdiv : Tendsto (fun N ↦ ∑ n ∈ Icc 1 N, Real.log (1 / ρ n) / (n : ℝ)^2) atTop atTop) :
    Tendsto (fun N ↦ ∑ n ∈ Icc 1 N, (1 + Real.log (ρ 1 / ρ n)) / (n : ℝ)^2)
      atTop atTop := by
  let C := |1 + Real.log (ρ 1)|
  have hs : Summable (fun n : ℕ ↦ C * (1 / (n : ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left C
  refine tendsto_atTop_mono (fun N ↦ ?_) (tendsto_atTop_add_const_right _
    (-(∑' n : ℕ, C * (1 / (n : ℝ)^2))) hdiv)
  have hle := hs.sum_le_tsum (Icc 1 N) (fun n _ ↦ mul_nonneg (abs_nonneg _) (by positivity))
  rw [← sub_eq_add_neg]
  refine (sub_le_sub_left hle _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun n hn ↦ ?_
  rw [mul_one_div, ← sub_div, Real.log_div one_ne_zero (hρ n (mem_Icc.mp hn).1).ne',
    Real.log_div (hρ 1 le_rfl).ne' (hρ n (mem_Icc.mp hn).1).ne', Real.log_one]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  dsimp [C]
  linarith [neg_le_abs (1 + Real.log (ρ 1))]

/-- Remark 14, conditional only on the continuous-density statement above.
The one-sided bound concerns strictly positive integer indices. -/
theorem decay_limit_of_cartwrightLevinson (hCL : CartwrightLevinsonDensity)
    {f y : ℤ → ℂ} (hf : Summable f) (hy : Summable y) (hf0 : f ≠ 0)
    (hcorr : ∀ m : ℤ, HasSum (fun n ↦ f n * y (n + m)) 0)
    {ρ : ℕ → ℝ} (hρ : ∀ n ≥ 1, 0 < ρ n) (hmono : AntitoneOn ρ (Set.Ici 1))
    (hbound : ∀ n : ℕ, 1 ≤ n → ‖y (n : ℤ)‖ ≤ ρ n)
    (hdiv : Tendsto (fun N ↦ ∑ n ∈ Icc 1 N, Real.log (1 / ρ n) / (n : ℝ)^2) atTop atTop) :
    y = 0 := by
  let b : ℕ → ℝ := fun n ↦ 1 + Real.log (ρ 1 / ρ n)
  have h₁ := hρ 1 le_rfl
  have hb : ∀ n ≥ 1, 0 < b n := by
    intro n hn
    have h : 1 ≤ ρ 1 / ρ n := (le_div_iff₀ (hρ n hn)).mpr
      (by simpa using hmono (Set.mem_Ici.mpr le_rfl) hn hn)
    exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg h)
  have hmb : MonotoneOn b (Set.Ici 1) := by
    intro i hi j hj hij
    exact add_le_add le_rfl (Real.log_le_log (div_pos h₁ (hρ i hi))
      (div_le_div_of_nonneg_left h₁.le (hρ j hj) (hmono hi hj hij)))
  let Y := circleSeries (fun n ↦ y (-n))
  have hy' : Summable (fun n ↦ y (-n)) := (Equiv.neg ℤ).summable_iff.mpr hy
  have hcoeff : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖AddCircle.fourierCoeff Y (-(n : ℤ))‖ ≤ C * Real.exp (-b n) := by
    refine ⟨Real.exp 1 * ρ 1, mul_pos (Real.exp_pos _) h₁, fun n hn ↦ ?_⟩
    have hn' := hρ n hn
    unfold Y b
    simp only [circleSeries_coeff hy', neg_neg, Real.exp_neg, Real.exp_add,
      Real.exp_log (div_pos h₁ hn')]
    refine (hbound n hn).trans_eq ?_
    field_simp
  rcases hCL Y (continuous_circleSeries hy') b hb hmb
      (normalized_log_diverges hρ hdiv) hcoeff with hY | hdense
  · have hrev := (circleSeries_eq_zero_iff hy').mp hY
    funext n
    simpa using congrFun hrev (-n)
  · obtain ⟨U,hU,hne,hgap⟩ := circleSeries_open_gap hf hy hf0 hcorr
    obtain ⟨t,ht,htU⟩ := hdense.exists_mem_open hU hne
    exact (ht (hgap t htU)).elim

end TI
