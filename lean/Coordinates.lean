module

public import Extensions

@[expose] public section

/-!
# Weighted coordinates in Corollary 2

For either scalar field, multiplication by a positive weight identifies the
weighted sequences isometrically with the ordinary space. These lemmas give
both directions of membership, uniqueness and the norm for each model used
in the bounded translation actions. No adjacent-ratio bound is needed here.
-/

open Filter Topology
open scoped ZeroAtInfty ENNReal
noncomputable section

namespace TI.Coordinates

variable {𝕜 : Type*} [RCLike 𝕜] {w : ℤ → ℝ} {p : ℝ≥0∞}

/-- Return to the original coordinates from the isometric model. -/
def unweight (w : ℤ → ℝ) : (ℤ → 𝕜) →ₗ[𝕜] (ℤ → 𝕜) where
  toFun x n := x n / (w n : 𝕜)
  map_add' x y := by ext1 n; exact add_div _ _ _
  map_smul' c x := by ext1 n; exact mul_div_assoc c (x n) (w n : 𝕜)

lemma unweight_apply (x : ℤ → 𝕜) (n : ℤ) : unweight w x n = x n / (w n : 𝕜) := rfl

lemma unweight_eq_iff (hw : ∀ n, 0 < w n) {x a : ℤ → 𝕜} :
    unweight w x = a ↔ x = fun n => a n * (w n : 𝕜) := by
  rw [funext_iff, funext_iff (f := x)]
  exact forall_congr' fun n => div_eq_iff (RCLike.ofReal_ne_zero.mpr (hw n).ne')

lemma unweight_norm (hw : ∀ n, 0 < w n) (x : ℤ → 𝕜) (n : ℤ) :
    ‖unweight w x n‖ * w n = ‖x n‖ := by
  rw [unweight_apply, norm_div, RCLike.norm_ofReal, abs_of_pos (hw n), div_mul_cancel₀ _ (hw n).ne']

/-- The weighted ℓᵖ condition is exactly representability, including at infinity. -/
theorem lp_iff (hw : ∀ n, 0 < w n) (a : ℤ → 𝕜) (p : ℝ≥0∞) :
    (∃! x : Scalar.Lp 𝕜 p, unweight w x = a) ↔
      Memℓp (E := fun _ : ℤ => 𝕜) (fun n => a n * (w n : 𝕜)) p := by
  constructor
  · rintro ⟨x,hx,_⟩
    rw [← (unweight_eq_iff hw).mp hx]
    exact x.memℓp
  · intro h
    refine ⟨⟨_,h⟩, (unweight_eq_iff hw).mpr rfl, fun y hy => ?_⟩
    exact lp.ext ((unweight_eq_iff hw).mp hy)

/-- At a finite positive exponent, membership is weighted summability. -/
theorem lp_finite_iff (hw : ∀ n, 0 < w n) (hp : 0 < p.toReal) (a : ℤ → 𝕜) :
    (∃! x : Scalar.Lp 𝕜 p, unweight w x = a) ↔
      Summable (fun n => (‖a n‖ * w n) ^ p.toReal) := by
  rw [lp_iff hw, memℓp_gen_iff hp]
  simp only [norm_mul, RCLike.norm_ofReal, abs_of_pos (hw _)]

/-- At infinity the weighted entries are bounded. -/
theorem lp_top_iff (hw : ∀ n, 0 < w n) (a : ℤ → 𝕜) :
    (∃! x : Scalar.Lp 𝕜 ⊤, unweight w x = a) ↔
      BddAbove (Set.range fun n => ‖a n‖ * w n) := by
  rw [lp_iff hw, memℓp_infty_iff]
  simp only [norm_mul, RCLike.norm_ofReal, abs_of_pos (hw _)]

/-- The weighted pth power sum is the pth power of the model norm. -/
theorem lp_norm (hw : ∀ n, 0 < w n) (hp : 0 < p.toReal) (x : Scalar.Lp 𝕜 p) :
    HasSum (fun n => (‖unweight w x n‖ * w n) ^ p.toReal) (‖x‖ ^ p.toReal) := by
  simp_rw [unweight_norm hw]
  exact ((memℓp_gen_iff hp).mp x.memℓp).hasSum_iff.mpr (lp.norm_rpow_eq_tsum hp x).symm

theorem lp_top_norm (hw : ∀ n, 0 < w n) (x : Scalar.Lp 𝕜 ⊤) :
    ‖x‖ = ⨆ n, ‖unweight w x n‖ * w n := by
  simp_rw [unweight_norm hw]
  exact lp.norm_eq_ciSup x

/-- The cofinite limit on the discrete integers is exactly the c₀ condition. -/
theorem c0_iff (hw : ∀ n, 0 < w n) (a : ℤ → 𝕜) :
    (∃! x : C₀(ℤ, 𝕜), unweight w x = a) ↔
      Tendsto (fun n => a n * (w n : 𝕜)) cofinite (𝓝 0) := by
  rw [← Filter.cocompact_eq_cofinite]
  constructor
  · rintro ⟨x,hx,_⟩
    rw [← (unweight_eq_iff hw).mp hx]
    exact zero_at_infty x
  · intro h
    let x : C₀(ℤ, 𝕜) :=
      { toFun := fun n => a n * (w n : 𝕜)
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := h }
    refine ⟨x, (unweight_eq_iff hw).mpr rfl, fun y hy => ?_⟩
    exact ZeroAtInftyContinuousMap.ext (congrFun ((unweight_eq_iff hw).mp hy))

theorem c0_norm (hw : ∀ n, 0 < w n) (x : C₀(ℤ, 𝕜)) :
    ‖x‖ = ⨆ n, ‖unweight w x n‖ * w n := by
  simp_rw [unweight_norm hw]
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_eq_iSup_norm x.toBCF

end TI.Coordinates
