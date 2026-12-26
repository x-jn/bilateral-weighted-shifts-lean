module

public import StrongCalculus

@[expose] public section

/-!
# Geometric means of commuting positive weights

For products of weights bounded below by a fixed positive multiple of the identity,
take the exponential of the arithmetic mean of their logarithms. The logarithm is
extended continuously to the whole real line before using strong continuity.
The product identity preserves the convention that a new weight acts on the left.
-/

open Filter Topology NormedSpace

noncomputable section
namespace TI.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def clippedLog (θ t : ℝ) : ℝ := Real.log (max θ t)

private lemma continuous_clippedLog {θ : ℝ} (hθ : 0 < θ) : Continuous (clippedLog θ) :=
  (continuous_const.max continuous_id).log fun t => (hθ.trans_le (le_max_left θ t)).ne'

private lemma lower_limit {A : ℕ → H →L[ℂ] H} {P : H →L[ℂ] H} {θ : ℝ}
    (hb : ∀ n, algebraMap ℝ (H →L[ℂ] H) θ ≤ A n)
    (ht : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (P x))) :
    algebraMap ℝ (H →L[ℂ] H) θ ≤ P := by
  apply sub_nonneg.mp
  exact strong_nonneg (A := fun n => A n - algebraMap ℝ (H →L[ℂ] H) θ)
    (fun n => sub_nonneg.mpr (hb n)) (fun x => (ht x).sub tendsto_const_nhds)

variable [CompleteSpace H]

private lemma log_on_interval {θ : ℝ} (hθ : 0 < θ) {B : H →L[ℂ] H}
    (hb : algebraMap ℝ (H →L[ℂ] H) θ ≤ B) :
    IsSelfAdjoint B ∧ cfc (clippedLog θ) B = CFC.log B ∧ exp (CFC.log B) = B := by
  have hB := IsSelfAdjoint.of_nonneg ((algebraMap_nonneg _ hθ.le).trans hb)
  have hsp := (algebraMap_le_iff_le_spectrum (R := ℝ) hB).mp hb
  refine ⟨hB, cfc_congr ?_, CFC.exp_log _ ?_⟩
  · intro t ht
    exact congrArg Real.log (max_eq_right (hsp t ht))
  · exact (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) B hB).mpr
      fun t ht => hθ.trans_le (hsp t ht)

private lemma exp_sum_logs (A W : ℕ → H →L[ℂ] H) {θ : ℝ}
    (hθ : 0 < θ) (hb : ∀ n, algebraMap ℝ (H →L[ℂ] H) θ ≤ A n)
    (hc : ∀ m n, Commute (A m) (A n))
    (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n) (n : ℕ) :
    exp (∑ i ∈ Finset.range n, CFC.log (A i)) = W n := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty, exp_zero, hw]
  | succ n ih =>
    have hcomm : Commute (CFC.log (A n)) (∑ i ∈ Finset.range n, CFC.log (A i)) :=
      Commute.sum_right _ _ _ fun i _ => ((hc i n).cfc_real Real.log).symm.cfc_real Real.log
    rw [Finset.sum_range_succ, add_comm, exp_add_of_commute hcomm,
      (log_on_interval hθ (hb n)).2.2, ih, hs]

private lemma exp_mean_pow (D : ℕ → H →L[ℂ] H) (n : ℕ) :
    exp ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, D i) ^ n =
      exp (∑ i ∈ Finset.range n, D i) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  by_cases hn : n = 0
  · subst n
    rw [pow_zero, Finset.range_zero, Finset.sum_empty, exp_zero]
  rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0), one_smul]

/-- The logarithm of the absolute value of each ordered product equals the sum of the
weight logarithms. The normalized logarithms converge strongly to the logarithm of the
strong limit of the weights. -/
theorem positive_log_means (A W : ℕ → H →L[ℂ] H) (P : H →L[ℂ] H) (θ : ℝ)
    (hθ : 0 < θ) (hb : ∀ n, algebraMap ℝ (H →L[ℂ] H) θ ≤ A n)
    (hc : ∀ m n, Commute (A m) (A n))
    (ht : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (P x)))
    (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n) :
    (∀ n, CFC.log (CFC.abs (W n)) = ∑ i ∈ Finset.range n, CFC.log (A i)) ∧
      ∀ x, Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ • CFC.log (CFC.abs (W n))) x)
        atTop (𝓝 (CFC.log P x)) := by
  have hlog : ∀ n, CFC.log (CFC.abs (W n)) = ∑ i ∈ Finset.range n, CFC.log (A i) := by
    intro n
    have hself : IsSelfAdjoint (∑ i ∈ Finset.range n, CFC.log (A i)) :=
      isSelfAdjoint_sum _ fun _ _ => IsSelfAdjoint.log
    rw [← exp_sum_logs A W hθ hb hc hw hs n, CFC.abs_of_nonneg _ hself.exp_nonneg,
      CFC.log_exp _ hself]
  refine ⟨hlog, fun x => ?_⟩
  have ha := fun n => log_on_interval hθ (hb n)
  have hp := log_on_interval hθ (lower_limit hb ht)
  have htlog := tendsto_cfc_strong (fun n => (ha n).1) hp.1 ht (continuous_clippedLog hθ) x
  simpa only [hlog, smul_apply, sum_apply, (ha _).2.1, hp.2.1] using htlog.cesaro_smul

/-- If commuting positive weights bounded below by $θ I$ with $θ>0$ converge strongly to $P$,
the positive $2n$-th roots of $W_n^*W_n$ converge strongly to the same operator.
For $n=0$ both products are $I$ and the normalized logarithm is defined to be zero. -/
theorem positive_means (A W : ℕ → H →L[ℂ] H) (P : H →L[ℂ] H) (θ : ℝ)
    (hθ : 0 < θ) (hb : ∀ n, algebraMap ℝ (H →L[ℂ] H) θ ≤ A n)
    (hc : ∀ m n, Commute (A m) (A n))
    (ht : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (P x)))
    (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n) :
    ∃ R : ℕ → H →L[ℂ] H, (∀ n, 0 ≤ R n) ∧
      (∀ n, R n ^ (2 * n) = star (W n) * W n) ∧
      ∀ x, Tendsto (fun n => R n x) atTop (𝓝 (P x)) := by
  obtain ⟨hlog, hlim⟩ := positive_log_means A W P θ hθ hb hc ht hw hs
  let M := fun n : ℕ => (n : ℝ)⁻¹ • CFC.log (CFC.abs (W n))
  have hM : ∀ n, IsSelfAdjoint (M n) := fun n =>
    (IsSelfAdjoint.all _).smul IsSelfAdjoint.log
  have hpow : ∀ n, exp (M n) ^ n = W n := by
    intro n
    unfold M
    rw [hlog, exp_mean_pow, exp_sum_logs A W hθ hb hc hw hs]
  refine ⟨fun n => exp (M n), fun n => (hM n).exp_nonneg, ?_, ?_⟩
  · intro n
    have hself := (IsSelfAdjoint.of_nonneg (hM n).exp_nonneg).pow n
    rw [mul_comm 2, pow_mul, sq, ← hpow n, hself.star_eq]
  · intro x
    have h := tendsto_cfc_strong hM IsSelfAdjoint.log hlim Real.continuous_exp x
    simpa only [CFC.real_exp_eq_normedSpace_exp (hM _),
      CFC.real_exp_eq_normedSpace_exp IsSelfAdjoint.log,
      (log_on_interval hθ (lower_limit hb ht)).2.2] using h

end TI.Spectral

#print axioms TI.Spectral.positive_log_means
#print axioms TI.Spectral.positive_means
