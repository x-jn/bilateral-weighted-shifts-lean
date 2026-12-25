module

public import Extensions

@[expose] public section

/-!
# Similarity to a shift with scalar weights

Uniformly bounded condition numbers allow a diagonal change of coordinates
on the whole sequence space, including the endpoint `p = ∞`.
-/

open scoped ENNReal

noncomputable section

namespace TI.Scalar

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [Nontrivial V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Normalize the products `W n` by their operator norms. The resulting diagonal
equivalence conjugates the shift to scalar multiplication by consecutive norm ratios. -/
theorem fibre_similarity (a : ℤ → V →L[𝕜] V)
    (T : lp (fun _ : ℤ => V) p →L[𝕜] lp (fun _ : ℤ => V) p)
    (hT : ∀ (x : lp (fun _ : ℤ => V) p) (n : ℤ), T x (n + 1) = a n (x n))
    (W R : ℤ → V →L[𝕜] V) (hWR : ∀ n, W n * R n = 1) (hRW : ∀ n, R n * W n = 1)
    (hs : ∀ n v, W (n + 1) v = a n (W n v))
    (hcond : ∃ C : ℝ, ∀ n, ‖W n‖ * ‖R n‖ ≤ C) :
    ∃ D : lp (fun _ : ℤ => V) p ≃L[𝕜] lp (fun _ : ℤ => V) p,
      (∀ x n, D x n = ((‖W n‖⁻¹ : ℝ) : 𝕜) • W n (x n)) ∧
      ∀ x (n : ℤ), D.symm (T (D x)) (n + 1) = ((‖W (n + 1)‖ / ‖W n‖ : ℝ) : 𝕜) • x n := by
  obtain ⟨C, hC⟩ := hcond
  have hC₀ : 0 ≤ C := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hC 0)
  have hw (n : ℤ) : ‖W n‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro h
    have := hWR n
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have hwr (n : ℤ) (v : V) : W n (R n v) = v := by
    simpa using congrArg (fun S : V →L[𝕜] V => S v) (hWR n)
  have hrw (n : ℤ) (v : V) : R n (W n v) = v := by
    simpa using congrArg (fun S : V →L[𝕜] V => S v) (hRW n)
  let A : ℤ → V →L[𝕜] V := fun n => ((‖W n‖⁻¹ : ℝ) : 𝕜) • W n
  let B : ℤ → V →L[𝕜] V := fun n => (‖W n‖ : 𝕜) • R n
  have hA (n : ℤ) : ‖A n‖ ≤ 1 := by
    rw [show A n = _ from rfl, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hw n)]
  have hB (n : ℤ) : ‖B n‖ ≤ C := by
    simpa only [B, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] using hC n
  let U := lp.mapCLM p A zero_le_one hA
  let J := lp.mapCLM p B hC₀ hB
  have hU (x : lp (fun _ : ℤ => V) p) (n : ℤ) :
      U x n = ((‖W n‖⁻¹ : ℝ) : 𝕜) • W n (x n) := rfl
  have hJ (x : lp (fun _ : ℤ => V) p) (n : ℤ) :
      J x n = (‖W n‖ : 𝕜) • R n (x n) := rfl
  have hUJ : U ∘L J = ContinuousLinearMap.id 𝕜 _ := by
    ext x n
    rw [ContinuousLinearMap.comp_apply, hU, hJ, map_smul, hwr, smul_smul,
      ← RCLike.ofReal_mul, inv_mul_cancel₀ (hw n), RCLike.ofReal_one, one_smul]
    rfl
  have hJU : J ∘L U = ContinuousLinearMap.id 𝕜 _ := by
    ext x n
    rw [ContinuousLinearMap.comp_apply, hJ, hU, map_smul, hrw, smul_smul,
      ← RCLike.ofReal_mul, mul_inv_cancel₀ (hw n), RCLike.ofReal_one, one_smul]
    rfl
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap U J hUJ hJU, hU, ?_⟩
  intro x n
  change J (T (U x)) (n + 1) = _
  rw [hJ, hT, hU, map_smul, ← hs, map_smul, hrw, smul_smul, ← RCLike.ofReal_mul,
    div_eq_mul_inv]

end TI.Scalar
