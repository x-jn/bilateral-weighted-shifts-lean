module

public import FibreRange
public import FibreBound

@[expose] public section

namespace TI.Scalar

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A transitive algebra whose conjugates are bounded for each of its elements
forces uniformly bounded condition numbers on a finite-dimensional fibre. -/
theorem fibre_condition [FiniteDimensional 𝕜 V]
    (W R : ℤ → V →L[𝕜] V) (hWR : ∀ n (x : V), W n (R n x) = x)
    (hRW : ∀ n (x : V), R n (W n x) = x)
    (S : Subalgebra 𝕜 (V →L[𝕜] V))
    (hb : ∀ B ∈ S, ∃ K : ℝ, ∀ n, ‖W n * B * R n‖ ≤ K)
    (hS : ∀ u : V, u ≠ 0 → ∀ φ : V →L[𝕜] 𝕜, φ ≠ 0 → ∃ B ∈ S, φ (B u) ≠ 0) :
    ∃ C : ℝ, ∀ n, ‖W n‖ * ‖R n‖ ≤ C := by
  have horbit : ∀ u : V, u ≠ 0 → ∀ v : V, ∃ K : ℝ, ∀ n, ‖W n v‖ ≤ K * ‖W n u‖ := by
    intro u hu v
    obtain ⟨B, hB, he⟩ := finite_range_transitive S hS (1 : V →L[𝕜] V)
      (by infer_instance) u hu v ⟨v, rfl⟩
    change B u = v at he
    obtain ⟨K, hK⟩ := hb B hB
    refine ⟨K, fun n => ?_⟩
    have h := (W n * B * R n).le_of_opNorm_le (hK n) (W n u)
    change ‖W n (B (R n (W n u)))‖ ≤ K * ‖W n u‖ at h
    rwa [hRW, he] at h
  obtain ⟨C, hC, hd⟩ := fibre_distortion (⊤ : Submodule 𝕜 V) W
    (fun u _ hu v _ => horbit u hu v)
  -- Take each operator norm by scaling the map. This also covers a zero multiplier.
  have bound (A : V →L[𝕜] V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (h : ∀ z : V, ‖A z‖ * a ≤ b * ‖z‖) : ‖A‖ * a ≤ b := by
    rw [mul_comm, ← abs_of_nonneg ha, ← RCLike.norm_ofReal (K := 𝕜), ← norm_smul]
    refine ContinuousLinearMap.opNorm_le_bound _ hb fun z => ?_
    change ‖(a : 𝕜) • A z‖ ≤ b * ‖z‖
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ha, mul_comm]
    exact h z
  refine ⟨C, fun n => bound (W n) (norm_nonneg _) hC fun y => ?_⟩
  rw [mul_comm]
  refine bound (R n) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) fun z => ?_
  simpa only [hWR] using hd n (R n z) trivial y trivial

end TI.Scalar
