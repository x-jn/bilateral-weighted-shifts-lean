module

public import FibreRange
public import FibreBound

@[expose] public section

namespace TI.Scalar

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A nonzero finite-rank member of the transitive algebra yields a vector and a
normalised functional with a uniform bound under the changes of coordinates. -/
theorem fibre_pair
    (W R : ℤ → V →L[𝕜] V) (hRW : ∀ n (x : V), R n (W n x) = x)
    (S : Subalgebra 𝕜 (V →L[𝕜] V))
    (hb : ∀ B ∈ S, ∃ K : ℝ, ∀ n, ‖W n * B * R n‖ ≤ K)
    (hS : ∀ u : V, u ≠ 0 → ∀ φ : V →L[𝕜] 𝕜, φ ≠ 0 → ∃ B ∈ S, φ (B u) ≠ 0)
    (F : V →L[𝕜] V) (hF : F ∈ S) (hne : F ≠ 0)
    (hfin : FiniteDimensional 𝕜 (LinearMap.range (F : V →ₗ[𝕜] V))) :
    ∃ v : V, v ≠ 0 ∧ ∃ φ : V →L[𝕜] 𝕜, φ v = 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ n (z : V), ‖φ (R n z)‖ * ‖W n v‖ ≤ K * ‖z‖ := by
  let E := LinearMap.range (F : V →ₗ[𝕜] V)
  -- Compose on the left with F so that all vectors in the distortion estimate lie in E.
  have reach (u : V) (hu : u ≠ 0) (v : V) (hv : v ∈ E) :
      ∃ H : V →L[𝕜] V, H u = v ∧ (∀ x, H x ∈ E) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ n (z : V), ‖W n (H (R n z))‖ ≤ K * ‖z‖ := by
    obtain ⟨B, hB, hBu⟩ := finite_range_transitive S hS F hfin u hu v hv
    obtain ⟨K, hK⟩ := hb (F * B) (S.mul_mem hF hB)
    exact ⟨F * B, hBu, fun x => ⟨B x, rfl⟩, K, (norm_nonneg _).trans (hK 0),
      fun n z => ContinuousLinearMap.le_of_opNorm_le _ (hK n) z⟩
  have compare : ∀ u ∈ E, u ≠ 0 → ∀ v ∈ E, ∃ K : ℝ, ∀ n, ‖W n v‖ ≤ K * ‖W n u‖ := by
    intro u _ hu v hv
    obtain ⟨H, hHu, _, K, _, hK⟩ := reach u hu v hv
    exact ⟨K, fun n => by simpa only [hRW, hHu] using hK n (W n u)⟩
  obtain ⟨C, hC, hdist⟩ := fibre_distortion E W compare
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hne
  let v := F x
  have hv : v ≠ 0 := hx
  have hvE : v ∈ E := ⟨x, rfl⟩
  obtain ⟨H, hHv, hH, K, hK₀, hK⟩ := reach v hv v hvE
  obtain ⟨η, hη⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hv
  refine ⟨v, hv, η.comp H, ?_, ‖η‖ * (C * ‖v‖) * K, by positivity, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hHv, hη]
  intro n z
  calc
    ‖(η.comp H) (R n z)‖ * ‖W n v‖
        ≤ ‖η‖ * ‖H (R n z)‖ * ‖W n v‖ :=
          mul_le_mul_of_nonneg_right (η.le_opNorm _) (norm_nonneg _)
    _ = ‖η‖ * (‖H (R n z)‖ * ‖W n v‖) := mul_assoc _ _ _
    _ ≤ ‖η‖ * (C * ‖v‖ * ‖W n (H (R n z))‖) :=
          mul_le_mul_of_nonneg_left (hdist n _ (hH _) v hvE) (norm_nonneg _)
    _ ≤ ‖η‖ * (C * ‖v‖ * (K * ‖z‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK n z)
            (mul_nonneg hC (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by simp only [mul_assoc]

end TI.Scalar

#print axioms TI.Scalar.fibre_pair
