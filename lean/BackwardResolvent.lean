module

public import Mathlib

@[expose] public section

/-!
# Bounded evaluations and closed ranges from a backward shift

The analytic realization is given by algebraic evaluation maps V.
The identity V(z)(x) - V(0)(x) = z V(z)(Tx) describes the backward shift.
No continuity of these evaluations is assumed.
-/

open Filter Topology
noncomputable section
namespace TI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Only the upper bound on the spectrum of the backward shift enters. -/
theorem backward_resolvent (T : E →L[ℂ] E) (hs : ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ < 1) : IsUnit (1 - z • T) := by
  by_cases h : z = 0
  · simp [h]
  have h₀ : z⁻¹ ∉ spectrum ℂ T := by
    intro hm
    have hw := hs _ hm
    rw [norm_inv] at hw
    exact (not_lt.mpr hw) ((one_lt_inv₀ (norm_pos_iff.mpr h)).mpr hz)
  have hi := (isUnit_iff_ne_zero.mpr h).map (algebraMap ℂ (E →L[ℂ] E))
  have he := hi.mul (spectrum.notMem_iff.mp h₀)
  rw [mul_sub, ← map_mul, mul_inv_cancel₀ h, map_one, ← Algebra.smul_def] at he
  exact he

/-- A genuine space of analytic functions has a left inverse for the
forward shift as soon as the coordinate laws for both shifts hold. -/
theorem backward_left_inverse (V : ℂ → E →ₗ[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (he : ∀ x y : E, (∀ z : ℂ, ‖z‖ < 1 → V z x = V z y) → x = y)
    (Z T : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (hT : ∀ x z, ‖z‖ < 1 → V z x - V 0 x = z * V z (T x)) :
    ∀ x : E, T (Z x) = x := by
  intro x
  have h (z : ℂ) (hz : ‖z‖ < 1) (h₀ : z ≠ 0) : V z (T (Z x)) = V z x := by
    apply mul_left_cancel₀ h₀
    rw [← hT _ _ hz, hZ _ _ hz, hZ _ 0 (by simp), zero_mul, sub_zero]
  apply he
  intro z hz
  by_cases h₀ : z = 0
  · subst z
    have hnear : (fun w => V w (T (Z x))) =ᶠ[𝓝[≠] (0 : ℂ)] fun w => V w x := by
      have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)
      filter_upwards [hball, self_mem_nhdsWithin] with w hw hw'
      exact h w (by simpa using hw) hw'
    exact tendsto_nhds_unique
      (((ha (T (Z x)) 0 hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hnear)
      ((ha x 0 hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact h z hz h₀

/-- The rank-one map I - ZT gives a constant vector and controls evaluation
at zero. The backward resolvent transports this bound to every interior point. -/
theorem backward_evaluations [Nontrivial E] (V : ℂ → E →ₗ[ℂ] ℂ)
    (he : ∀ x y : E, (∀ z : ℂ, ‖z‖ < 1 → V z x = V z y) → x = y)
    (Z T : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (hT : ∀ x z, ‖z‖ < 1 → V z x - V 0 x = z * V z (T x))
    (hs : ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ 1) :
    (∃ e : E, ∀ z : ℂ, ‖z‖ < 1 → V z e = 1) ∧
      ∃ W : ℂ → E →L[ℂ] ℂ, ∀ z : ℂ, ‖z‖ < 1 → ∀ x, W z x = V z x := by
  have hR (z : ℂ) (hz : ‖z‖ < 1) : ∃ R : E →L[ℂ] E, ∀ x, V z x = V 0 (R x) := by
    obtain ⟨U, hU⟩ := backward_resolvent T hs z hz
    let R : E →L[ℂ] E := ↑(U⁻¹)
    have hid : (1 - z • T) * R = 1 := by rw [← hU]; exact U.val_inv
    refine ⟨R, fun x => ?_⟩
    have hx : R x - z • T (R x) = x := congrArg (fun F : E →L[ℂ] E => F x) hid
    calc V z x = V z (R x - z • T (R x)) := congrArg (V z) hx.symm
         _ = V 0 (R x) := by rw [map_sub, map_smul, smul_eq_mul, ← hT _ z hz]; abel
  have h₀ : ∃ x : E, V 0 x ≠ 0 := by
    by_contra! hn
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    apply hx
    apply he
    intro z hz
    obtain ⟨R, hR'⟩ := hR z hz
    rw [hR', hn, map_zero]
  obtain ⟨x, hx⟩ := h₀
  let P := (1 : E →L[ℂ] E) - Z * T
  have hp (v : E) (z : ℂ) (hz : ‖z‖ < 1) : V z (P v) = V 0 v := by
    change V z (v - Z (T v)) = _
    rw [map_sub, hZ _ _ hz, ← hT _ _ hz]
    abel
  let e := (V 0 x)⁻¹ • P x
  have he₁ (z : ℂ) (hz : ‖z‖ < 1) : V z e = 1 := by
    unfold e
    rw [map_smul, smul_eq_mul, hp _ _ hz, inv_mul_cancel₀ hx]
  have he₀ : e ≠ 0 := by
    intro h
    have := he₁ 0 (by simp)
    rw [h, map_zero] at this
    exact zero_ne_one this
  have heq (y : E) : P y = V 0 y • e := by
    apply he
    intro z hz
    rw [hp _ _ hz, map_smul, he₁ z hz, smul_eq_mul, mul_one]
  have hbound (y : E) : ‖V 0 y‖ ≤ (‖P‖ / ‖e‖) * ‖y‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr he₀), ← norm_smul, ← heq]
    exact P.le_opNorm _
  let L := (V 0).mkContinuous _ hbound
  have hex (z : ℂ) : ∃ W : E →L[ℂ] ℂ, ‖z‖ < 1 → ∀ y, W y = V z y := by
    by_cases hz : ‖z‖ < 1
    · obtain ⟨R, hR'⟩ := hR z hz
      exact ⟨L ∘L R, fun _ y => (hR' y).symm⟩
    exact ⟨0, fun h => (hz h).elim⟩
  choose W hW using hex
  exact ⟨⟨e, he₁⟩, W, hW⟩

end TI

#print axioms TI.backward_resolvent
#print axioms TI.backward_left_inverse
#print axioms TI.backward_evaluations
