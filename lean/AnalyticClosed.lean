module

public import Mathlib

@[expose] public section

/-!
# Closedness of the normalized zero-free locus

Continuity of each point evaluation and analyticity give uniformly bounded
evaluations on any interior circle by Banach–Steinhaus. Combining this
estimate with the minimum modulus principle yields closedness in norm.
-/

open Filter Topology Metric
noncomputable section

namespace TI

/-- A normalized analytic function has no zeros on a sufficiently small
circle around any prescribed interior point. -/
theorem analytic_nonzero_circle {f : ℂ → ℂ}
    (ha : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ f w) (hx : f 0 = 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r + ‖z‖ < 1 ∧ ∀ w ∈ sphere z r, f w ≠ 0 := by
  have ha' : AnalyticOnNhd ℂ f (ball 0 1) := fun w hw => ha w (by simpa using hw)
  have he : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
    apply not_frequently.mp
    intro hf
    have h := ha'.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (by simpa using hz : z ∈ ball (0 : ℂ) 1) hf
    have h₀ : f 0 = 0 := h (mem_ball_self one_pos)
    exact one_ne_zero (hx.symm.trans h₀)
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsWithin_iff.mp he
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hδ (sub_pos.mpr hz))
  refine ⟨r, hr, lt_sub_iff_add_lt.mp (lt_min_iff.mp hr').2, fun w hw => ?_⟩
  rw [mem_sphere] at hw
  exact hd ⟨mem_ball.mpr (hw.trans_lt (lt_min_iff.mp hr').1),
    show w ≠ z from dist_pos.mp (hw.symm ▸ hr)⟩

/-- On a zero-free closed disc some boundary point has modulus at most
the modulus at the centre. -/
theorem analytic_minimum_on_circle {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : DifferentiableOn ℂ f (closedBall z r))
    (hfree : ∀ w ∈ closedBall z r, f w ≠ 0) :
    ∃ w ∈ sphere z r, ‖f w‖ ≤ ‖f z‖ := by
  have hd : DiffContOnCl ℂ f⁻¹ (closedBall z r) := by
    apply DifferentiableOn.diffContOnCl
    rw [isClosed_closedBall.closure_eq]
    exact ha.inv hfree
  have hzc : z ∈ closedBall z r := mem_closedBall_self hr.le
  obtain ⟨w, hw, hw'⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_closedBall ⟨z, hzc⟩ hd
  rw [frontier_closedBall z hr.ne'] at hw
  have h : ‖(f z)⁻¹‖ ≤ ‖(f w)⁻¹‖ := hw' (subset_closure hzc)
  rw [norm_inv, norm_inv] at h
  exact ⟨w, hw, (inv_le_inv₀ (norm_pos_iff.mpr (hfree z hzc))
    (norm_pos_iff.mpr (hfree w (sphere_subset_closedBall hw)))).mp h⟩

/-- In a Banach space with continuous point evaluations representing analytic
functions on the open unit disc, normalized zero-free vectors form a closed set. -/
theorem isClosed_normalized_free {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (V : ℂ → E →L[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z) :
    IsClosed {x : E | V 0 x = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → V z x ≠ 0} := by
  apply isClosed_of_closure_subset
  intro x hx
  have hx₀ : V 0 x = 1 := by
    have hc : IsClosed {y : E | V 0 y = 1} := isClosed_eq (V 0).continuous continuous_const
    refine hc.closure_subset_iff.mpr ?_ hx
    exact fun _ hy => hy.1
  refine ⟨hx₀, fun z hz => ?_⟩
  obtain ⟨r, hr, hrz, hcircle⟩ := analytic_nonzero_circle (ha x) hx₀ hz
  have hdisc (w : ℂ) (hw : w ∈ closedBall z r) : ‖w‖ < 1 := by
    rw [mem_closedBall, dist_eq_norm] at hw
    exact ((norm_le_norm_sub_add w z).trans (add_le_add_left hw _)).trans_lt hrz
  have hcont (y : E) : ContinuousOn (fun w => V w y) (sphere z r) :=
    fun w hw => (ha y w (hdisc w (sphere_subset_closedBall hw))).continuousAt.continuousWithinAt
  have hb : ∃ B : ℝ, ∀ w : sphere z r, ‖V w‖ ≤ B := by
    apply banach_steinhaus (g := fun w : sphere z r => V w)
    intro y
    obtain ⟨C, hC⟩ := (isCompact_sphere z r).exists_bound_of_continuousOn (hcont y)
    exact ⟨C, fun w => hC w w.property⟩
  obtain ⟨B, hB⟩ := hb
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (hcont x).norm
  have hc : IsClosed {y : E | ‖V w x‖ ≤ B * ‖x - y‖ + ‖V z y‖} :=
    isClosed_le continuous_const (by fun_prop)
  have hle : ‖V w x‖ ≤ B * ‖x - x‖ + ‖V z x‖ := by
    refine hc.closure_subset_iff.mpr ?_ hx
    intro y hy
    obtain ⟨v, hv, hmin'⟩ := analytic_minimum_on_circle (f := fun t => V t y) (z := z) hr
      (fun t h => (ha y t (hdisc t h)).differentiableAt.differentiableWithinAt)
      (fun t h => hy.2 t (hdisc t h))
    calc ‖V w x‖ ≤ ‖V v x‖ := hmin hv
         _ ≤ ‖V v x - V v y‖ + ‖V v y‖ := norm_le_norm_sub_add _ _
         _ ≤ B * ‖x - y‖ + ‖V z y‖ := by
           rw [← map_sub]
           exact add_le_add ((V v).le_of_opNorm_le (hB ⟨v, hv⟩) _) hmin'
  rw [sub_self, norm_zero, mul_zero, zero_add] at hle
  exact norm_pos_iff.mp ((norm_pos_iff.mpr (hcircle w hw)).trans_le hle)

end TI

#print axioms TI.analytic_nonzero_circle
#print axioms TI.analytic_minimum_on_circle
#print axioms TI.isClosed_normalized_free
