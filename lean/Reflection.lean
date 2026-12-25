module

public import Extensions

public section

namespace TI

/-- The weight `w n = 2 ^ n` admits all integer translations, but reflection
takes the indicator of the negative integers out of the weighted space. -/
theorem reflection_example (p : ℝ) (hp : 1 ≤ p) :
    let w : ℤ → ℝ := fun n => (2 : ℝ) ^ n
    let g : ℤ → ℝ := fun n => if n < 0 then 1 else 0
    (∀ n, 0 < w n) ∧ (∀ k : ℤ, ∃ C : ℝ, ∀ n, w (k + n) ≤ C * w n) ∧
    Summable (fun n : ℤ => |g n * w n| ^ p) ∧
    ¬ Summable (fun n : ℤ => |g (-n) * w n| ^ p) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  dsimp only
  refine ⟨fun n => by positivity, fun k => ⟨(2 : ℝ) ^ k, fun n =>
    (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) k n).le⟩, ?_, ?_⟩
  · apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · have hnat (n : ℕ) : ¬ (n : ℤ) < 0 := by omega
      simp [hnat, Real.zero_rpow hp₀.ne']
    · -- On the negative half-line, compare with the geometric series of ratio 1/2.
      apply (summable_nat_add_iff 1).mp
      have hgeo := summable_geometric_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
        ((summable_nat_add_iff 1).mpr hgeo)
      intro n
      have hneg : -((n + 1 : ℕ) : ℤ) < 0 := by omega
      rw [ite_eq_left hneg, one_mul, zpow_neg, zpow_natCast, ← inv_pow,
        abs_of_nonneg (by positivity)]
      exact Real.rpow_le_self_of_le_one (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) hp
  · -- After reflection, every term on the positive half-line is at least one.
    intro h
    have hpos := (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp h).1
    have hone : Summable (fun _ : ℕ => (1 : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => zero_le_one) ?_ hpos
      intro n
      have hneg : -((n + 1 : ℕ) : ℤ) < 0 := by omega
      rw [ite_eq_left hneg, one_mul, zpow_natCast, abs_of_nonneg (by positivity)]
      exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) hp₀.le
    exact one_ne_zero ((summable_const_iff _).mp hone)

end TI

#print axioms TI.reflection_example
