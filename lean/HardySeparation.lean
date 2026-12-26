module

public import HardyCyclic
public import AnalyticOrbit

@[expose] public section

/-!
# Metric separation for a nearest normalized zero-free vector

An exact minimizer has error coefficient zero in the variation estimate.
Its distance from the target bounds the distance to every normalized limit
of its in-space bounded analytic multiples.
-/

noncomputable section
namespace TI.Hardy

variable {σ : ℕ → ℝ} {Z : H →L[ℂ] H}

theorem free_iff_evaluation (hσ : SPlus σ) (f : H) :
    NoZeros σ f ↔ ∀ z : ℂ, ‖z‖ < 1 → evaluation hσ z f ≠ 0 := by
  constructor
  · intro h z hz
    rw [evaluation_apply hσ _ hz]
    exact h z hz
  · intro h z hz
    rw [← evaluation_apply hσ _ hz]
    exact h z hz

/-- The nearest-point inequality persists on the normalized part of a
closed linear subspace, including limits which may have zeros. -/
theorem closest_bound (hσ : SPlus σ) (g f : H) (hf : coeff σ f 0 = 1) (hfz : NoZeros σ f)
    (hmin : ∀ y : H, coeff σ y 0 = 1 → NoZeros σ y → ‖f - g‖ ≤ ‖y - g‖)
    {x : H} (hx : x ∈ (dominatedMultiples (evaluation hσ) f).topologicalClosure)
    (hx₀ : coeff σ x 0 = 1) : ‖f - g‖ ≤ ‖x - g‖ := by
  have ht := variation_estimate 0 le_rfl (evaluation hσ) g f
    ((evaluation_at_zero hσ _).trans hf) ((free_iff_evaluation hσ _).mp hfz)
    (fun y hy hy' => by
      rw [zero_mul, add_zero]
      exact hmin y ((evaluation_at_zero hσ _).symm.trans hy) ((free_iff_evaluation hσ _).mpr hy'))
    hx ((evaluation_at_zero hσ _).trans hx₀)
  simpa using ht

/-- No sequence of polynomial multiples of f can approach the distinct
normalized target g. -/
theorem noncyclic_of_closest (hσ : SPlus σ) (hZ : IsZ σ Z)
    (g f : H) (hg : coeff σ g 0 = 1) (hf : coeff σ f 0 = 1) (hfz : NoZeros σ f)
    (hne : f ≠ g) (hmin : ∀ y : H, coeff σ y 0 = 1 → NoZeros σ y → ‖f - g‖ ≤ ‖y - g‖) :
    ¬ Cyclic Z f := by
  intro h
  have hl := Submodule.topologicalClosure_mono
    (orbit_le_dominated (evaluation hσ) Z (evaluation_z hσ hZ) f)
  unfold Cyclic at h
  rw [h] at hl
  have hd := closest_bound hσ g f hf hfz hmin (hl Submodule.mem_top) hg
  rw [sub_self, norm_zero] at hd
  exact (not_le_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) hd

end TI.Hardy

#print axioms TI.Hardy.closest_bound
#print axioms TI.Hardy.noncyclic_of_closest
