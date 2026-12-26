module

public import Mathlib

@[expose] public section

/-!
# Positive roots and logarithmic growth of ordered products

The product `W` may have noncommuting factors. The positive root is defined
also for singular products. The logarithmic description uses invertibility
only for the particular product being considered.
-/

noncomputable section

namespace TI.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a product of length `n > 0`, the positive `2n`-th root of `W* W`. -/
def canonicalRoot (W : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (star W * W) ^ ((2 * (n : ℝ))⁻¹)

theorem canonicalRoot_nonneg (W : H →L[ℂ] H) (n : ℕ) : 0 ≤ canonicalRoot W n :=
  CFC.rpow_nonneg

theorem canonicalRoot_pow (W : H →L[ℂ] H) (n : ℕ) (hn : 0 < n) :
    canonicalRoot W n ^ (2 * n) = star W * W := by
  rw [← CFC.rpow_natCast _ _ (canonicalRoot_nonneg W n), Nat.cast_mul, Nat.cast_ofNat,
    canonicalRoot, CFC.rpow_rpow_of_exponent_nonneg _ _ _ (by positivity) (by positivity)
      (star_mul_self_nonneg W), inv_mul_cancel₀ (by positivity), CFC.rpow_one _ (star_mul_self_nonneg W)]

/-- Taking the `n`-th power recovers the positive part in the polar decomposition. -/
theorem canonicalRoot_pow_eq_abs (W : H →L[ℂ] H) (n : ℕ) (hn : 0 < n) :
    canonicalRoot W n ^ n = CFC.abs W := by
  have hpos : 0 ≤ canonicalRoot W n ^ n := by
    rw [← CFC.rpow_natCast _ _ (canonicalRoot_nonneg W n)]
    exact CFC.rpow_nonneg
  apply (CFC.sq_eq_sq_iff _ _ hpos (CFC.abs_nonneg W)).mp
  rw [← pow_mul, Nat.mul_comm n 2, canonicalRoot_pow W n hn, CFC.abs_sq]

/-- Normalized real logarithm of the absolute value of the product. -/
def growthLog (W : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (n : ℝ)⁻¹ • CFC.log (CFC.abs W)

theorem growthLog_sa (W : H →L[ℂ] H) (n : ℕ) : IsSelfAdjoint (growthLog W n) :=
  (IsSelfAdjoint.all ((n : ℝ)⁻¹)).smul IsSelfAdjoint.log

theorem exp_growthLog (W : H →L[ℂ] H) (n : ℕ) (hW : IsUnit W) (hn : 0 < n) :
    cfc Real.exp (growthLog W n) = canonicalRoot W n := by
  have hpos : IsStrictlyPositive (star W * W) :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr ⟨W, hW, rfl⟩
  have hr : IsStrictlyPositive (canonicalRoot W n) := IsStrictlyPositive.rpow _ _ hpos
  rw [CFC.real_exp_eq_normedSpace_exp (growthLog_sa W n), growthLog,
    ← canonicalRoot_pow_eq_abs W n hn, CFC.log_pow' n _ hr, ← Nat.cast_smul_eq_nsmul ℝ n,
    inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0), CFC.exp_log _ hr]

end TI.Spectral

#print axioms TI.Spectral.canonicalRoot_nonneg
#print axioms TI.Spectral.canonicalRoot_pow
#print axioms TI.Spectral.canonicalRoot_pow_eq_abs
#print axioms TI.Spectral.growthLog_sa
#print axioms TI.Spectral.exp_growthLog
