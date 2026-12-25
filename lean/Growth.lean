module

public import Decay
public import Extensions

@[expose] public section

/-!
# Polynomial growth of biorthogonal orbit pairs

For Remark 12 choose a degree divisible by four. One factor of
`1 + n²` gives a summable majorant after absorbing the norm products.
-/

noncomputable section
namespace TI

/-- An integer majorant for a real exponent of polynomial growth. -/
lemma polynomial_majorant {κ : ℝ} {d : ℕ} (hd : κ ≤ (d : ℝ)) (n : ℤ) :
    (1 + |(n : ℝ)|) ^ κ ≤ (1 + (n : ℝ)^2) ^ d := by
  have hi : |n| ≤ n ^ 2 := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [abs_of_neg hn]
      nlinarith [show n ≤ -1 by omega]
    · simp [hn]
    · rw [abs_of_pos hn]
      nlinarith [show 1 ≤ n by omega]
  have hr : |(n : ℝ)| ≤ (n : ℝ)^2 := by exact_mod_cast hi
  refine (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1 + |(n : ℝ)|) hd).trans ?_
  rw [Real.rpow_natCast]
  gcongr

/-- **Remark 12.** The two-sided orbit criterion allows polynomial growth of the
products of the norms. The power is arbitrary and the operator need not be invertible. -/
theorem hasNHS_of_polynomial_orbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (x : ℤ → E) (ξ : ℤ → E →L[ℂ] ℂ)
    (hAx : ∀ n, A (x n) = x (n + 1)) (hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z)
    (hbi : ∀ m n, ξ m (x n) = if n = m then 1 else 0)
    (hratio : BddAbove (Set.range fun n => ‖x n‖ / ‖x (n + 1)‖))
    (c κ : ℝ) (hprod : ∀ n, ‖x n‖ * ‖ξ n‖ ≤ c * (1 + |(n : ℝ)|) ^ κ) :
    HasNHS A := by
  have hx (n : ℤ) : 0 < ‖x n‖ := by
    apply norm_pos_iff.2
    intro hn
    simpa [hn] using hbi n n
  have hc : 0 ≤ c := by
    have h := hprod 0
    simpa using (mul_nonneg (hx 0).le (norm_nonneg _)).trans h
  obtain ⟨R, hR⟩ := hratio
  let C := max ‖A‖ R
  have h1 (n) : ‖x (n + 1)‖ ≤ C * ‖x n‖ := by
    rw [← hAx]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx n).le)
  have h2 (n) : ‖x n‖ ≤ C * ‖x (n + 1)‖ :=
    (div_le_iff₀ (hx (n + 1))).mp ((hR ⟨n, rfl⟩).trans (le_max_right _ _))
  have hC : 0 < C := pos_of_mul_pos_left ((hx _).trans_le (h1 0)) (hx 0).le
  have hφ (n : ℤ) : |Real.log ‖x (n + 1)‖ - Real.log ‖x n‖| ≤ Real.log C := by
    have ha := Real.log_le_log (hx _) (h1 n)
    have hb := Real.log_le_log (hx _) (h2 n)
    rw [Real.log_mul hC.ne' (hx _).ne'] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨d, hd⟩ := exists_nat_ge κ
  let k := 4 * (d + 1)
  let K := Real.sqrt (2 * (k : ℝ) + 3) * Real.exp (2 * (k : ℝ) * (Real.log C + k / 2))
  have hK : 0 < K := by dsimp [K]; positivity
  have hk : (k : ℝ) / 4 = ((d + 1 : ℕ) : ℝ) := by unfold k; push_cast; ring
  obtain ⟨f, y, hf0, hy0, hf, hy, h⟩ :=
    exists_pair_decay (fun n => Real.log ‖x n‖) (Real.log C) hφ k (by unfold k; omega)
  refine Scalar.hasNHS_of_summable_pair A x ξ hAx hAξ hbi
    (f := f) (y := y) ?_ ?_ ?_ ?_ (fun m => (h m).2)
  · intro eq; simpa [hf0] using congrFun eq 0
  · intro eq; simpa [hy0] using congrFun eq 0
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_bound (K * ‖x 0‖))
    have hn := hx n
    have h₀ := hx 0
    have hfn := hf n
    rw [hk, Real.rpow_natCast, Real.exp_sub, Real.exp_log h₀, Real.exp_log hn] at hfn
    let a := 1 + (n : ℝ)^2
    have ha : 1 ≤ a := le_add_of_nonneg_right (sq_nonneg _)
    have ha' : 0 < a := by linarith
    calc
      ‖f n‖ * ‖x n‖ ≤ K * (‖x 0‖ / ‖x n‖) / a^(d+1) * ‖x n‖ :=
        mul_le_mul_of_nonneg_right hfn hn.le
      _ = (K * ‖x 0‖) / a^(d+1) := by field_simp
      _ ≤ (K * ‖x 0‖) / a := by
        exact div_le_div_of_nonneg_left (by positivity) ha' (le_self_pow₀ ha (by omega))
      _ = _ := by rw [mul_one_div]
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_bound (K * c / ‖x 0‖))
    have hn := hx n
    have h₀ := hx 0
    have hyn := hy n
    rw [hk, Real.rpow_natCast, Real.exp_sub, Real.exp_log hn, Real.exp_log h₀] at hyn
    let a := 1 + (n : ℝ)^2
    have ha : 0 < a := by dsimp [a]; positivity
    have hp : ‖x n‖ * ‖ξ n‖ ≤ c * a^d :=
      (hprod n).trans (mul_le_mul_of_nonneg_left (polynomial_majorant hd n) hc)
    calc
      ‖y n‖ * ‖ξ n‖ ≤ K * (‖x n‖ / ‖x 0‖) / a^(d+1) * ‖ξ n‖ :=
        mul_le_mul_of_nonneg_right hyn (norm_nonneg _)
      _ = (K / (‖x 0‖ * a^(d+1))) * (‖x n‖ * ‖ξ n‖) := by field_simp
      _ ≤ (K / (‖x 0‖ * a^(d+1))) * (c * a^d) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (K * c / ‖x 0‖) * (1 / a) := by rw [pow_succ]; field_simp

end TI
