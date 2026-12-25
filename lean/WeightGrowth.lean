module

public import Countable

public section

open Filter Topology

namespace TI.Family

/-- On the negative half-line the quotient of successive weights in Remark 15
grows faster than every power. The factor one half comes from the unsquared norm. -/
theorem successive_weight_growth {β : ℝ} {q : ℕ}
    (hβ : 1 / 2 < β) (_hβ' : β < 1) (_hq : 1 ≤ q) :
    (∀ n : ℤ, n < 0 → weight β (q + 1) n / weight β q n = Real.exp (|(n : ℝ)| ^ β / 2)) ∧
    ∀ d : ℕ, Tendsto (fun k : ℕ =>
      (k : ℝ) ^ d / (weight β (q + 1) (-(k : ℤ)) / weight β q (-(k : ℤ)))) atTop (𝓝 0) := by
  have ratio (n : ℤ) (hn : n < 0) :
      weight β (q + 1) n / weight β q n = Real.exp (|(n : ℝ)| ^ β / 2) := by
    have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
    simp only [weight, exponent, ite_eq_left hn, abs_of_neg hn', ← Real.exp_sub]
    congr 1
    ring
  refine ⟨ratio, fun d => ?_⟩
  have hb : 0 < β := one_half_pos.trans hβ
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hs := isLittleO_rpow_exp_pos_mul_atTop ((d : ℝ) / β) one_half_pos
  refine (hs.tendsto_div_nhds_zero.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hn : -(k : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hk)
  simp only [Function.comp_apply, ratio _ hn, Int.cast_neg, Int.cast_natCast, abs_neg,
    Nat.abs_cast, ← Real.rpow_mul (Nat.cast_nonneg k), mul_div_cancel₀ _ hb.ne', Real.rpow_natCast]
  rw [one_div_mul_eq_div]

end TI.Family
