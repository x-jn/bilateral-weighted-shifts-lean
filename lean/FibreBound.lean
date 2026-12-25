module

public import Extensions

@[expose] public section

/-!
# Uniform distortion on a finite-dimensional subspace

Restrict the maps to the subspace, then cover the product of its two unit spheres.
An error of half the restricted operator norm makes each local estimate stable under
perturbations of both vectors. Taking the operator norm absorbs this error.
-/

open Set Metric Filter Topology

namespace TI.Scalar

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A comparison constant for each fixed pair of directions can be chosen uniformly
on a finite-dimensional subspace. The maps need not be injective. -/
theorem fibre_distortion (E : Submodule 𝕜 V) [FiniteDimensional 𝕜 E]
    (W : ℤ → V →L[𝕜] V)
    (h : ∀ u ∈ E, u ≠ 0 → ∀ v ∈ E, ∃ C : ℝ, ∀ n, ‖W n v‖ ≤ C * ‖W n u‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (x : V), x ∈ E → ∀ y : V, y ∈ E →
      ‖x‖ * ‖W n y‖ ≤ C * ‖y‖ * ‖W n x‖ := by
  let A : ℤ → E →L[𝕜] V := fun n => (W n).comp E.subtypeL
  let S := sphere (0 : E) 1
  let good (c : ℝ) : Set (E × E) :=
    {p | ∀ n, ‖A n p.2‖ ≤ c * ‖A n p.1‖ + ‖A n‖ / 2}
  have mono : Monotone good := by
    intro c d hcd p hp n
    exact (hp n).trans (add_le_add (mul_le_mul_of_nonneg_right hcd (norm_nonneg _)) le_rfl)
  have cover : S ×ˢ S ⊆ ⋃ c, interior (good c) := by
    rintro ⟨u, v⟩ ⟨hu, _⟩
    have hu' : (u : V) ≠ 0 := by
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      intro hz
      have hzero := congrArg norm hz
      rw [Submodule.norm_coe, hu1, norm_zero] at hzero
      exact one_ne_zero hzero
    obtain ⟨c, hc⟩ := h u u.property hu' v v.property
    refine mem_iUnion.mpr ⟨|c|, mem_interior_iff_mem_nhds.mpr ?_⟩
    have small : ∀ᶠ p : E × E in 𝓝 (u, v), ‖v - p.2‖ + |c| * ‖p.1 - u‖ < 1 / 2 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
    filter_upwards [small] with p hp
    intro n
    have near (x y : E) : ‖A n y‖ ≤ ‖A n x‖ + ‖A n‖ * ‖x - y‖ := by
      apply (norm_le_norm_add_norm_sub (A n x) (A n y)).trans
      rw [← map_sub]
      exact add_le_add le_rfl ((A n).le_opNorm _)
    have huv : ‖A n v‖ ≤ |c| * ‖A n u‖ :=
      (hc n).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))
    linarith only [near v p.2, huv, mul_le_mul_of_nonneg_left (near p.1 u) (abs_nonneg c),
      mul_le_mul_of_nonneg_left hp.le (norm_nonneg (A n))]
  let := FiniteDimensional.proper 𝕜 E
  have compact : IsCompact S := isCompact_sphere _ _
  obtain ⟨c, hc⟩ := (compact.prod compact).elim_directed_cover
    (fun c => interior (good c)) (fun _ => isOpen_interior) cover
    (fun a b => ⟨max a b, interior_mono (mono (le_max_left _ _)),
      interior_mono (mono (le_max_right _ _))⟩)
  have bound (n : ℤ) (u : E) (hu : ‖u‖ = 1) : ‖A n‖ ≤ 2 * |c| * ‖A n u‖ := by
    have op : ‖A n‖ ≤ |c| * ‖A n u‖ + ‖A n‖ / 2 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro v hv
      have hpair : (u, v) ∈ S ×ˢ S :=
        ⟨mem_sphere_zero_iff_norm.mpr hu, mem_sphere_zero_iff_norm.mpr hv⟩
      exact mono (le_abs_self c) (interior_subset (hc hpair)) n
    linarith only [op]
  refine ⟨2 * |c|, by positivity, ?_⟩
  intro n x hx y hy
  by_cases hzero : x = 0
  · simp [hzero]
  let u : E := ⟨x, hx⟩
  let v : E := ⟨y, hy⟩
  have hu : u ≠ 0 := fun hz => hzero (congrArg Subtype.val hz)
  have hnorm := bound n ((‖u‖⁻¹ : 𝕜) • u) (norm_smul_inv_norm hu)
  rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ (norm_pos_iff.mpr hu)] at hnorm
  change ‖u‖ * ‖A n v‖ ≤ 2 * |c| * ‖v‖ * ‖A n u‖
  calc
    _ ≤ ‖u‖ * (‖A n‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((A n).le_opNorm v) (norm_nonneg _)
    _ = ‖A n‖ * ‖u‖ * ‖v‖ := by ring
    _ ≤ 2 * |c| * ‖A n u‖ * ‖v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = _ := by ring

end TI.Scalar
