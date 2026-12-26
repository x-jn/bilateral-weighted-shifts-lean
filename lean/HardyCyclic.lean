module

public import HardyCompact

@[expose] public section

/-!
# Cyclic vectors in the one-sided coefficient space

All Hilbert space elements below are the coefficient vectors of the original
weighted Hardy space. In particular the shift is not replaced by an isometry.
-/

open Filter Topology
noncomputable section
namespace TI.Hardy

/-- The nonnegative shifts of x have dense complex linear span. -/
def Cyclic (Z : H →L[ℂ] H) (x : H) : Prop :=
  (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) x)).topologicalClosure = ⊤

/-- No zeros in the open unit disc. Normalization is imposed separately. -/
def NoZeros (σ : ℕ → ℝ) (x : H) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → eval σ x z ≠ 0

variable {σ : ℕ → ℝ}

theorem eval_smul (_hσ : SPlus σ) (c : ℂ) (x : H) {z : ℂ} (_hz : ‖z‖ < 1) :
    eval σ (c • x) z = c * eval σ x z := by
  unfold eval
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  change c * x.val n / (σ n : ℂ) * z ^ n = c * (x.val n / (σ n : ℂ) * z ^ n)
  ring

theorem eval_add (hσ : SPlus σ) (x y : H) {z : ℂ} (hz : ‖z‖ < 1) :
    eval σ (x + y) z = eval σ x z + eval σ y z := by
  unfold eval
  rw [← (Summable.of_norm (coeff_summable hσ x z hz)).tsum_add
    (Summable.of_norm (coeff_summable hσ y z hz))]
  refine tsum_congr fun n => ?_
  change (x.val n + y.val n) / (σ n : ℂ) * z ^ n =
    x.val n / (σ n : ℂ) * z ^ n + y.val n / (σ n : ℂ) * z ^ n
  rw [add_div, add_mul]

theorem eval_bound (hσ : SPlus σ) {z : ℂ} (hz : ‖z‖ < 1) (x : H) :
    ‖eval σ x z‖ ≤ (∑' k, 1 / σ k * ‖z‖ ^ k) * ‖x‖ := by
  have hs := coeff_summable hσ x z hz
  have hd := (disc_majorant hσ (show 0 ≤ (1 : ℝ) from zero_le_one) (norm_nonneg z) hz).mul_right ‖x‖
  rw [← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum ?_ hs hd)
  intro k
  rw [coeff, norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (hσ.pos k).le]
  have hk : ‖x.val k‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x.val k
  calc ‖x.val k‖ / σ k * ‖z‖ ^ k ≤ ‖x‖ / σ k * ‖z‖ ^ k :=
         mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk (hσ.pos k).le) (by positivity)
       _ = 1 / σ k * ‖z‖ ^ k * ‖x‖ := by ring

/-- Bounded point evaluation, extended by zero off the open disc. -/
def evaluation (hσ : SPlus σ) (z : ℂ) : H →L[ℂ] ℂ :=
  if hz : ‖z‖ < 1 then
    LinearMap.mkContinuous
      { toFun := fun x => eval σ x z
        map_add' := fun x y => eval_add hσ x y hz
        map_smul' := fun c x => eval_smul hσ c x hz } _ (eval_bound hσ hz)
  else 0

theorem evaluation_apply (hσ : SPlus σ) (x : H) {z : ℂ} (hz : ‖z‖ < 1) :
    evaluation hσ z x = eval σ x z := by
  rw [evaluation, dite_eq_left hz]
  rfl

theorem evaluation_at_zero (hσ : SPlus σ) (x : H) : evaluation hσ 0 x = coeff σ x 0 := by
  rw [evaluation_apply hσ x (by simp : ‖(0 : ℂ)‖ < 1), eval_zero]

theorem evaluation_z (hσ : SPlus σ) {Z : H →L[ℂ] H} (hZ : IsZ σ Z)
    (x : H) (z : ℂ) (hz : ‖z‖ < 1) : evaluation hσ z (Z x) = z * evaluation hσ z x := by
  rw [evaluation_apply hσ _ hz, evaluation_apply hσ _ hz, z_evaluation hσ hZ _ _ hz]

theorem analytic_evaluation (hσ : SPlus σ) (x : H) (z : ℂ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (fun w => evaluation hσ w x) z := by
  apply (analyticAt_eval hσ x z hz).congr
  filter_upwards [Metric.isOpen_ball.mem_nhds
    (by simpa using hz : z ∈ Metric.ball (0 : ℂ) 1)] with w hw
  exact (evaluation_apply hσ x (by simpa using hw : ‖w‖ < 1)).symm

end TI.Hardy
