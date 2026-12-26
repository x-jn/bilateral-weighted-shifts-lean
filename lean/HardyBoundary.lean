module

public import HardyDensity

@[expose] public section

/-!
# The reciprocal-square threshold for bounded analytic multiples

In the summable regime the whole space is bounded in the supremum norm
on its unit ball. The dominated multiples of a given function are dense
exactly when that function is bounded below in modulus on the disc.
-/

noncomputable section
namespace TI.Hardy

variable {σ : ℕ → ℝ}

/-- Uniform boundedness of point evaluations in the summable regime. -/
theorem uniform_evaluation (hσ : SPlus σ) (hs : Summable (fun n : ℕ => (σ n)⁻¹ ^ 2)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : H, ∀ z : ℂ, ‖z‖ < 1 → ‖evaluation hσ z x‖ ≤ K * ‖x‖ := by
  let B := ∑' n : ℕ, (σ n)⁻¹ ^ 2
  have hb : 0 ≤ B := tsum_nonneg (fun _ => sq_nonneg _)
  refine ⟨(1+B)/2, by positivity, ?_⟩
  intro x z hz
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  rw [evaluation_apply hσ _ hz]
  have hl := (coeff_summable hσ x z hz).mul_left (2*‖x‖)
  have hr := (coeff_hasSum hσ.pos x).summable.add (hs.mul_left (‖x‖ ^ 2))
  have hle := Summable.tsum_le_tsum (f := fun n => 2*‖x‖ * ‖coeff σ x n * z ^ n‖)
    (g := fun n => ‖coeff σ x n‖ ^ 2 * σ n ^ 2 + ‖x‖ ^ 2 * (σ n)⁻¹ ^ 2)
    (by
      intro n
      rw [norm_mul, norm_pow]
      have ha : ‖coeff σ x n‖ * ‖z‖ ^ n ≤ ‖coeff σ x n‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)
      refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * ‖x‖)).trans ?_
      have hσn := hσ.pos n
      nlinarith [sq_nonneg (‖coeff σ x n‖ * σ n - ‖x‖ * (σ n)⁻¹),
        show ‖coeff σ x n‖ * σ n * (‖x‖ * (σ n)⁻¹) = ‖coeff σ x n‖ * ‖x‖ by field_simp])
    hl hr
  rw [tsum_mul_left, (coeff_hasSum hσ.pos x).summable.tsum_add (hs.mul_left (‖x‖ ^ 2)),
    (coeff_hasSum hσ.pos x).tsum_eq, tsum_mul_left] at hle
  refine (norm_tsum_le_tsum_norm (coeff_summable hσ x z hz)).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * ‖x‖)
  exact hle.trans_eq (by unfold B; ring)

private lemma near_one (hσ : SPlus σ) {K : ℝ} (hK : 0 < K)
    (hk : ∀ x : H, ∀ z : ℂ, ‖z‖ < 1 → ‖evaluation hσ z x‖ ≤ K * ‖x‖)
    {u x : H} (hu : ∀ z : ℂ, ‖z‖ < 1 → eval σ u z = 1) (hx : ‖u - x‖ < (1/2) / K)
    (z : ℂ) (hz : ‖z‖ < 1) : 1 / 2 ≤ ‖evaluation hσ z x‖ := by
  have hlt := hk (u-x) z hz
  rw [map_sub] at hlt
  have ht := norm_le_norm_sub_add (evaluation hσ z u) (evaluation hσ z x)
  have hone : evaluation hσ z u = 1 := (evaluation_apply hσ u hz).trans (hu z hz)
  rw [show ‖evaluation hσ z u‖ = 1 by rw [hone, norm_one]] at ht
  linarith [(lt_div_iff₀ hK).mp hx]

/-- When all reciprocal squares sum, density for bounded analytic multiples
is equivalent to being bounded away from zero on the open disc. -/
theorem dominated_dense_iff (hσ : SPlus σ) (hs : Summable (fun n : ℕ => (σ n)⁻¹ ^ 2))
    (f : H) :
    (dominatedMultiples (evaluation hσ) f).topologicalClosure = ⊤ ↔
      ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, ‖z‖ < 1 → m ≤ ‖evaluation hσ z f‖ := by
  obtain ⟨K, hK, hk⟩ := uniform_evaluation hσ hs
  constructor
  · intro h
    obtain ⟨u, hu⟩ := exists_one σ hσ
    have hm : u ∈ closure (dominatedMultiples (evaluation hσ) f : Set H) := by
      change u ∈ (dominatedMultiples (evaluation hσ) f).topologicalClosure
      rw [h]
      exact Submodule.mem_top
    obtain ⟨x, ⟨C, hC, hx⟩, hd⟩ :=
      Metric.mem_closure_iff.mp hm ((1/2) / K) (by positivity)
    rw [dist_eq_norm] at hd
    refine ⟨(1/2)/(C+1), by positivity, fun z hz => ?_⟩
    rw [div_le_iff₀ (by positivity : 0 < C+1)]
    exact (near_one hσ hK hk hu hd z hz).trans ((hx z hz).trans (by
      rw [mul_comm _ (C+1)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  · rintro ⟨m, hm, hl⟩
    apply top_unique
    intro x _
    apply Submodule.le_topologicalClosure
    refine ⟨K * ‖x‖ / m, by positivity, fun z hz => ?_⟩
    exact (hk x z hz).trans ((div_mul_cancel₀ (K * ‖x‖) hm.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hl z hz) (by positivity)))

/-- The exact threshold for norm density of the strong obstruction among
normalized zero-free functions. This equivalence concerns all in-space
bounded analytic multiples. The implication to polynomial noncyclicity
is in dense_noncyclic. -/
theorem dominated_density_iff (hσ : SPlus σ) :
    (∀ u : H, coeff σ u 0 = 1 → NoZeros σ u → ∀ ε : ℝ, 0 < ε →
      ∃ f : H, ‖u - f‖ < ε ∧ coeff σ f 0 = 1 ∧ NoZeros σ f ∧
        (dominatedMultiples (evaluation hσ) f).topologicalClosure ≠ ⊤) ↔
      ¬ Summable (fun n : ℕ => (σ n)⁻¹ ^ 2) := by
  constructor
  · intro h hs
    obtain ⟨K, hK, hk⟩ := uniform_evaluation hσ hs
    obtain ⟨u, hu⟩ := exists_one σ hσ
    have hu₀ : coeff σ u 0 = 1 := by rw [← eval_zero]; exact hu 0 (by simp)
    obtain ⟨f, huf, _, _, hnd⟩ := h u hu₀ (fun z hz => by rw [hu z hz]; simp)
      ((1/2)/K) (by positivity)
    exact hnd ((dominated_dense_iff hσ hs f).mpr ⟨1/2, by norm_num, near_one hσ hK hk hu huf⟩)
  · intro hd u hu₀ hu ε hε
    obtain ⟨Z, hZ⟩ := exists_shift σ hσ
    obtain ⟨f, huf, hf₀, hf, _, ht⟩ := dense_noncyclic hσ hZ hd u hu₀ hu ε hε
    exact ⟨f, huf, hf₀, hf, ht⟩

end TI.Hardy

#print axioms TI.Hardy.uniform_evaluation
#print axioms TI.Hardy.dominated_dense_iff
#print axioms TI.Hardy.dominated_density_iff
