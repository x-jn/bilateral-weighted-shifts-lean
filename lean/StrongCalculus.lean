module

public import Mathlib

@[expose] public section

/-!
# Strong limits and the continuous functional calculus

For a strongly convergent sequence of bounded self-adjoint operators,
uniform boundedness puts every spectrum in one compact interval. Polynomial
approximation there gives strong convergence for any fixed continuous real
function. All convergence statements below are pointwise on vectors.
-/

open Filter Topology
open scoped Polynomial
noncomputable section

namespace TI.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : ℕ → H →L[ℂ] H} {L : H →L[ℂ] H}

/-- Positivity passes to a strong limit by testing inner products. -/
theorem strong_nonneg (hA : ∀ j, 0 ≤ A j)
    (ht : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (L x))) : 0 ≤ L := by
  have hp := fun j => ContinuousLinearMap.nonneg_iff_isPositive.mp (hA j)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  constructor
  · intro x y
    have h₁ := (ht x).inner (𝕜 := ℂ) (tendsto_const_nhds (x := y))
    have h₂ := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (ht y)
    exact tendsto_nhds_unique (h₁.congr fun j => (hp j).inner_left_eq_inner_right x y) h₂
  · intro x
    exact ge_of_tendsto ((ht x).inner (𝕜 := ℂ) (tendsto_const_nhds (x := x))).re
      (.of_forall fun j => (hp j).re_inner_nonneg_left x)

variable [CompleteSpace H]

private lemma strong_bounded (ht : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (L x))) :
    ∃ R : ℝ, ∀ j, ‖A j‖ ≤ R := by
  apply banach_steinhaus
  intro x
  obtain ⟨C, hC⟩ := (ht x).norm.bddAbove_range
  exact ⟨C, fun j => hC ⟨j, rfl⟩⟩

/-- A strongly convergent sequence may act on a convergent sequence of vectors. -/
theorem tendsto_apply_strong (ht : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (L x)))
    {u : ℕ → H} {v : H} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => A j (u j)) atTop (𝓝 (L v)) := by
  obtain ⟨R, hR⟩ := strong_bounded ht
  have hbound := (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul R
  rw [mul_zero] at hbound
  have hzero : Tendsto (fun j => A j (u j - v)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun j => norm_nonneg _) (fun j => ?_))
    exact ((A j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hR j) (norm_nonneg _))
  simpa only [map_sub, sub_add_cancel, zero_add] using hzero.add (ht v)

private lemma tendsto_aeval_strong (ht : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (L x)))
    (p : ℝ[X]) (x : H) :
    Tendsto (fun j => Polynomial.aeval (A j) p x) atTop (𝓝 (Polynomial.aeval L p x)) := by
  induction p using Polynomial.induction_on with
  | C r =>
    simp only [Polynomial.aeval_C]
    exact tendsto_const_nhds
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X]
    simp only [map_mul, Polynomial.aeval_X] at ih ⊢
    exact tendsto_apply_strong ht ih

/-- Strong continuity along sequences for the real continuous functional calculus. -/
theorem tendsto_cfc_strong (hA : ∀ j, IsSelfAdjoint (A j)) (hL : IsSelfAdjoint L)
    (ht : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (L x))) {f : ℝ → ℝ}
    (hf : Continuous f) (x : H) :
    Tendsto (fun j => cfc f (A j) x) atTop (𝓝 (cfc f L x)) := by
  obtain ⟨C, hC⟩ := strong_bounded ht
  let R := max C ‖L‖
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 3 / (‖x‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hx : δ * ‖x‖ ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans ?_
    exact (div_mul_cancel₀ _ (by positivity : ‖x‖ + 1 ≠ 0)).le
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn δ hδ
  have happrox (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (hBR : ‖B‖ ≤ R) :
      dist (Polynomial.aeval B p x) (cfc f B x) ≤ ε / 3 := by
    have hdiff : ‖Polynomial.aeval B p - cfc f B‖ ≤ δ := by
      rw [← cfc_polynomial p B hB, ← cfc_sub _ _ _ (by fun_prop) hf.continuousOn]
      refine norm_cfc_le hδ.le fun t ht' => ?_
      rw [Real.norm_eq_abs]
      apply (hp t _).le
      rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
      exact (spectrum.norm_le_norm_of_mem ht').trans hBR
    rw [dist_eq_norm]
    change ‖(Polynomial.aeval B p - cfc f B) x‖ ≤ ε / 3
    exact ((Polynomial.aeval B p - cfc f B).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)).trans hx)
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_aeval_strong ht p x)
    (ε / 3) (by positivity)] with j hj
  refine (dist_triangle4_left (Polynomial.aeval (A j) p x) (Polynomial.aeval L p x) _ _).trans_lt ?_
  refine (add_lt_add_of_lt_of_le hj (add_le_add
    (happrox (A j) (hA j) ((hC j).trans (le_max_left _ _)))
    (happrox L hL (le_max_right _ _)))).trans_le ?_
  linarith

end TI.Spectral

#print axioms TI.Spectral.strong_nonneg
#print axioms TI.Spectral.tendsto_apply_strong
#print axioms TI.Spectral.tendsto_cfc_strong
