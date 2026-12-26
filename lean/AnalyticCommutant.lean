module

public import Esterle

@[expose] public section

/-!
# Pointwise action of the commutant and division in the closed space of bounded multiples

The evaluation kernel at a is the range of Z - a. A commuting operator
therefore acts on the one-dimensional quotient by a scalar of modulus
at most its norm. The closed space of dominated products is invariant
under the full commutant, even if polynomials need not be dense.
-/

open Filter Topology
noncomputable section
namespace TI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Division on the ambient space follows from the backward resolvent. -/
theorem division_of_backward (V : ℂ → E →ₗ[ℂ] ℂ)
    (he : ∀ x y : E, (∀ z : ℂ, ‖z‖ < 1 → V z x = V z y) → x = y)
    (Z T : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (hT : ∀ x z, ‖z‖ < 1 → V z x - V 0 x = z * V z (T x))
    (hs : ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ 1) (a : ℂ) (ha : ‖a‖ < 1)
    (x : E) (hx : V a x = 0) : ∃ y, Z y - a • y = x := by
  obtain ⟨U, hU⟩ := backward_resolvent T hs a ha
  let R : E →L[ℂ] E := ↑(U⁻¹)
  have hid : (1 - a • T) * R = 1 := by rw [← hU]; exact U.val_inv
  have hR : R x - a • T (R x) = x := congrArg (fun F : E →L[ℂ] E => F x) hid
  have h₀ : V 0 (R x) = 0 := by
    rw [← hR, map_sub, map_smul, smul_eq_mul, ← hT _ a ha] at hx
    simpa only [sub_sub_cancel] using hx
  have hz : Z (T (R x)) = R x := by
    apply he
    intro z h
    rw [hZ _ _ h, ← hT _ _ h, h₀, sub_zero]
  exact ⟨T (R x), by rw [hz, hR]⟩

/-- The multiplier value of any commuting operator at a point has modulus
at most the operator norm. Here e has evaluation one at that point. -/
theorem evaluation_of_commuting (Z : E →L[ℂ] E) (a : ℂ) (V : E →L[ℂ] ℂ)
    (hZ : ∀ x, V (Z x) = a * V x)
    (hd : ∀ x, V x = 0 → ∃ y, Z y - a • y = x)
    (e : E) (he : V e = 1) (C : E →L[ℂ] E) (hc : C ∘L Z = Z ∘L C) :
    (∀ x, V (C x) = V (C e) * V x) ∧ ‖V (C e)‖ ≤ ‖C‖ := by
  have hv (x) : V (C x) = V (C e) * V x := by
    obtain ⟨y, hy⟩ := hd (x - V x • e)
      (by rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self])
    have h := congrArg (fun w => V (C w)) hy
    have hcomm : C (Z y) = Z (C y) := congrArg (fun D : E →L[ℂ] E => D y) hc
    change V (C (Z y - a • y)) = V (C (x - V x • e)) at h
    rw [map_sub, map_smul, hcomm, map_sub, hZ, map_smul, smul_eq_mul, sub_self,
      map_sub, map_smul, map_sub, map_smul, smul_eq_mul, mul_comm] at h
    exact sub_eq_zero.mp h.symm
  have hne : V ≠ 0 := fun h => one_ne_zero (he.symm.trans (by rw [h]; rfl))
  have hcomp : V ∘L C = V (C e) • V := ContinuousLinearMap.ext hv
  have hb := V.opNorm_comp_le C
  rw [hcomp, norm_smul, mul_comm ‖V‖] at hb
  exact ⟨hv, le_of_mul_le_mul_right hb (norm_pos_iff.mpr hne)⟩

/-- The closed space of dominated vectors is invariant under the whole
commutant of the coordinate multiplier. -/
theorem dominated_hyperinvariant (V : ℂ → E →L[ℂ] ℂ)
    (Z : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (hd : ∀ a : ℂ, ‖a‖ < 1 → ∀ x, V a x = 0 → ∃ y, Z y - a • y = x)
    (e : E) (he : ∀ z : ℂ, ‖z‖ < 1 → V z e = 1) (f : E)
    (C : E →L[ℂ] E) (hc : C ∘L Z = Z ∘L C) :
    ∀ x ∈ (dominatedMultiples V f).topologicalClosure,
      C x ∈ (dominatedMultiples V f).topologicalClosure := by
  let D := dominatedMultiples V f
  let N := D.topologicalClosure
  suffices N ≤ N.comap C.toLinearMap from fun _ hx => this hx
  refine Submodule.topologicalClosure_minimal D ?_
    ((Submodule.isClosed_topologicalClosure D).preimage C.continuous)
  rintro x ⟨K, hk, hx⟩
  change C x ∈ N
  apply Submodule.le_topologicalClosure
  refine ⟨‖C‖ * K, by positivity, fun z hz => ?_⟩
  obtain ⟨hv, hb⟩ := evaluation_of_commuting Z z (V z) (fun y => hZ y z hz)
    (hd z hz) e (he z hz) C hc
  rw [hv, norm_mul, mul_assoc]
  exact mul_le_mul hb (hx z hz) (norm_nonneg _) (norm_nonneg _)

/-- If (z-a)y is dominated by f, the quotient y/f is bounded near a
by continuity and away from a by the given domination. -/
private lemma remove_factor (V : ℂ → E →L[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (Z : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (f : E) (hf : ∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) (a : ℂ) (h : ‖a‖ < 1)
    (y : E) (hy : Z y - a • y ∈ dominatedMultiples V f) : y ∈ dominatedMultiples V f := by
  let q (z : ℂ) := V z y / V z f
  have hq : ContinuousAt q a := (ha y a h).continuousAt.div (ha f a h).continuousAt (hf a h)
  have hsmall : ∀ᶠ z in 𝓝 a, ‖q z‖ < ‖q a‖ + 1 :=
    hq.norm.tendsto.eventually_lt_const (lt_add_one _)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hsmall
  obtain ⟨K, hK, hk⟩ := hy
  refine ⟨max (‖q a‖ + 1) (K / δ), le_max_of_le_left (by positivity), fun z hz => ?_⟩
  rcases lt_or_ge (dist z a) δ with hnear | hfar
  · have hlt := hd hnear
    unfold q at hlt
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr (hf z hz))] at hlt
    exact hlt.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hle := hk z hz
    rw [map_sub, hZ y z hz, map_smul, smul_eq_mul, ← sub_mul, norm_mul, ← dist_eq_norm] at hle
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm ‖V z y‖]
    exact (mul_le_mul_of_nonneg_right hfar (norm_nonneg _)).trans hle

/-- Division survives taking the closure of all dominated multiples. -/
theorem dominated_division (V : ℂ → E →L[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (Z : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (f : E) (hf : ∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) (a : ℂ) (h : ‖a‖ < 1)
    (hd : ∀ x, V a x = 0 → ∃ y, Z y - a • y = x)
    (hc : IsClosedMap (Z - a • (1 : E →L[ℂ] E))) :
    let N := (dominatedMultiples V f).topologicalClosure
    ∀ x ∈ N, V a x = 0 → ∃ y ∈ N, Z y - a • y = x := by
  intro N x hx hx₀
  let D := Z - a • (1 : E →L[ℂ] E)
  let M := N.map D.toLinearMap ⊔ Submodule.span ℂ {f}
  have hNc : IsClosed (N : Set E) := Submodule.isClosed_topologicalClosure _
  have hMc : IsClosed (M : Set E) := Submodule.isClosed_sup_finiteDimensional _ _ (hc _ hNc)
  have hle : N ≤ M := by
    refine Submodule.topologicalClosure_minimal _ ?_ hMc
    intro w hw
    let c := V a w / V a f
    have h₀ : V a (w - c • f) = 0 := by
      unfold c
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hf a h), sub_self]
    obtain ⟨y, hy⟩ := hd _ h₀
    have hw' : Z y - a • y ∈ dominatedMultiples V f := by
      rw [hy]
      exact (dominatedMultiples V f).sub_mem hw
        ((dominatedMultiples V f).smul_mem c (self_mem_dominated V f))
    have hy' : y ∈ N := Submodule.le_topologicalClosure _ (remove_factor V ha Z hZ f hf a h y hw')
    exact Submodule.mem_sup.mpr ⟨_, ⟨y, hy', rfl⟩, c • f,
      Submodule.mem_span_singleton.mpr ⟨c,rfl⟩, (sub_eq_iff_eq_add.mp hy.symm).symm⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, _, hv, he⟩ := Submodule.mem_sup.mp (hle hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  change Z y - a • y + c • f = x at he
  have hz := congrArg (V a) he
  rw [map_add, map_sub, hZ _ _ h, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    sub_self, zero_add, hx₀] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_right (hf a h)
  exact ⟨y, hy, by simpa [hzero] using he⟩

end TI

#print axioms TI.division_of_backward
#print axioms TI.evaluation_of_commuting
#print axioms TI.dominated_hyperinvariant
#print axioms TI.dominated_division
