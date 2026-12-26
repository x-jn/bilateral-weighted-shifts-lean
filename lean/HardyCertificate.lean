module

public import HardyResult

@[expose] public section

/-!
# A single separating functional from the nearest point

The complex inner product is conjugate-linear in the first variable.
The functional annihilates even the norm closure of all dominated products.
-/

open scoped InnerProductSpace
noncomputable section
namespace TI.Hardy

variable {σ : ℕ → ℝ}

/-- For any nearest normalized zero-free f to g, the vector f - g is
orthogonal to the constant-term kernel in the space of bounded multiples. -/
theorem closest_orthogonal (hσ : SPlus σ) (g f : H)
    (hf : coeff σ f 0 = 1) (hfz : NoZeros σ f)
    (hmin : ∀ y : H, coeff σ y 0 = 1 → NoZeros σ y → ‖f - g‖ ≤ ‖y - g‖)
    {x : H} (hx : x ∈ (dominatedMultiples (evaluation hσ) f).topologicalClosure)
    (hx₀ : coeff σ x 0 = 0) : ⟪f - g, x⟫_ℂ = 0 := by
  let D := (dominatedMultiples (evaluation hσ) f).topologicalClosure
  let K := D ⊓ LinearMap.ker (evaluation hσ 0).toLinearMap
  have hmem : f ∈ D := Submodule.le_topologicalClosure _ (self_mem_dominated _ _)
  have h₀ (w : K) : coeff σ (f - w.val) 0 = 1 := by
    have h : evaluation hσ 0 w.val = 0 := w.property.2
    rw [← evaluation_at_zero hσ, map_sub, h, sub_zero, evaluation_at_zero, hf]
  have hbest : ‖(f-g) - (0 : H)‖ = ⨅ w : K, ‖(f-g) - w.val‖ := by
    apply le_antisymm
    · apply le_ciInf
      intro w
      rw [sub_zero, sub_right_comm]
      exact closest_bound hσ g f hf hfz hmin (D.sub_mem hmem w.property.1) (h₀ w)
    · exact ciInf_le_of_le (f := fun w : K => ‖(f-g) - w.val‖)
        ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (0 : K) le_rfl
  have hxK : x ∈ K := ⟨hx, (evaluation_at_zero hσ _).trans hx₀⟩
  simpa only [sub_zero] using
    (K.norm_eq_iInf_iff_inner_eq_zero (K.zero_mem)).mp hbest x hxK

/-- For a normalized target with a zero, an explicit nonzero continuous
functional annihilates the entire closed space of dominated multiples. -/
theorem closest_functional (hσ : SPlus σ) (g : H)
    (hg : coeff σ g 0 = 1) (hz : ¬ NoZeros σ g) :
    ∃ (f : H) (L : H →L[ℂ] ℂ), coeff σ f 0 = 1 ∧ NoZeros σ f ∧
      (∀ y : H, coeff σ y 0 = 1 → NoZeros σ y → ‖f - g‖ ≤ ‖y - g‖) ∧
      (∀ x : H, L x = ⟪f - g, x⟫_ℂ - coeff σ x 0 * ⟪f - g, f⟫_ℂ) ∧
      L (f - g) = (‖f - g‖ : ℂ) ^ 2 ∧ L ≠ 0 ∧
      ∀ x ∈ (dominatedMultiples (evaluation hσ) f).topologicalClosure, L x = 0 := by
  obtain ⟨_, he⟩ := exists_one σ hσ
  obtain ⟨f, hf, hfz, hmin⟩ := closest_zeroFree hσ he g
  let L := innerSL ℂ (f - g) - ⟪f - g, f⟫_ℂ • evaluation hσ 0
  have hL (x : H) : L x = ⟪f - g, x⟫_ℂ - coeff σ x 0 * ⟪f - g, f⟫_ℂ := by
    change ⟪f - g, x⟫_ℂ - ⟪f - g, f⟫_ℂ * evaluation hσ 0 x = _
    rw [evaluation_at_zero, mul_comm]
  have hh : L (f - g) = (‖f - g‖ : ℂ) ^ 2 := by
    rw [hL, ← evaluation_at_zero hσ, map_sub, evaluation_at_zero, evaluation_at_zero,
      hf, hg, sub_self, zero_mul, sub_zero, inner_self_eq_norm_sq_to_K]
    rfl
  refine ⟨f, L, hf, hfz, hmin, hL, hh, ?_, ?_⟩
  · intro h
    have hne : f ≠ g := by rintro rfl; exact hz hfz
    have hr : (‖f - g‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    rw [h] at hh
    exact pow_ne_zero 2 hr hh.symm
  · intro x hx
    let D := (dominatedMultiples (evaluation hσ) f).topologicalClosure
    have hm : f ∈ D := Submodule.le_topologicalClosure _ (self_mem_dominated _ _)
    have hm' := D.sub_mem hx (D.smul_mem (coeff σ x 0) hm)
    have h₀ : coeff σ (x - coeff σ x 0 • f) 0 = 0 := by
      rw [← evaluation_at_zero hσ, map_sub, map_smul, evaluation_at_zero, evaluation_at_zero,
        hf, smul_eq_mul, mul_one, sub_self]
    rw [hL, ← inner_smul_right, ← inner_sub_right]
    exact closest_orthogonal hσ g f hf hfz hmin hm' h₀

end TI.Hardy

#print axioms TI.Hardy.closest_orthogonal
#print axioms TI.Hardy.closest_functional
