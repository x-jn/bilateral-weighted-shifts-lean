module

public import HardyResult
public import AnalyticResult

@[expose] public section

/-!
# Density of normalized zero-free noncyclic functions

When the reciprocal squares of the weights have divergent sum, point
evaluation on the positive-degree polynomials becomes arbitrarily large
uniformly on circles tending to the boundary. A small perturbation can
therefore insert a zero without changing the constant term.
-/

open Filter Topology Metric
open scoped ComplexConjugate
noncomputable section
namespace TI.Hardy

variable {σ : ℕ → ℝ}

private lemma large_circle (hd : ¬ Summable (fun n : ℕ => (σ n)⁻¹ ^ 2)) (B : ℝ) :
    ∃ (F : Finset ℕ) (r : ℝ), 0 ∉ F ∧ 0 < r ∧ r < 1 ∧
      B < ∑ n ∈ F, (r ^ n / σ n) ^ 2 := by
  have hu : ∃ F : Finset ℕ, 0 ∉ F ∧ B < ∑ n ∈ F, (σ n)⁻¹ ^ 2 := by
    by_contra! h
    apply hd
    refine summable_of_sum_range_le (c := max 0 (B + (σ 0)⁻¹ ^ 2))
      (fun _ => sq_nonneg _) ?_
    rintro (_ | n)
    · simp
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.succ_pos n))]
    exact (add_le_add_left (h _ (Finset.notMem_erase _ _)) _).trans (le_max_right _ _)
  obtain ⟨F, hF, hB⟩ := hu
  let s (r : ℝ) := ∑ n ∈ F, (r ^ n / σ n) ^ 2
  have hs : Continuous s := by unfold s; fun_prop
  have hh : B < s 1 := by simpa [s] using hB
  have hl : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  obtain ⟨r, ⟨hr₀, hr₁⟩, hr'⟩ := ((hl.and hr).and
    (((hs.tendsto 1).mono_left nhdsWithin_le_nhds).eventually_const_lt hh)).exists
  exact ⟨F, r, hF, hr₀, hr₁, hr'⟩

/-- A finite evaluation kernel with vanishing constant term and exact energy. -/
theorem finite_kernel (hσ : SPlus σ) (F : Finset ℕ) (hF : 0 ∉ F) (w : ℂ) :
    ∃ v : H, coeff σ v 0 = 0 ∧ ‖v‖ ^ 2 = ∑ n ∈ F, (‖w‖ ^ n / σ n) ^ 2 ∧
      eval σ v w = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  let a (n : ℕ) : ℂ := if n ∈ F then conj (w ^ n) / (σ n : ℂ) ^ 2 else 0
  obtain ⟨v, hv⟩ := exists_coeff hσ.pos a (summable_of_ne_finset_zero
    (s := F) (fun n hn => by simp [a, hn]))
  have hnorm : ‖v‖ ^ 2 = ∑ n ∈ F, (‖w‖ ^ n / σ n) ^ 2 := by
    rw [← (coeff_hasSum hσ.pos v).tsum_eq,
      tsum_eq_sum (s := F) (fun n hn => by simp [hv, a, hn])]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hv, show a n = _ from ite_eq_left hn, norm_div, Complex.norm_conj,
      norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hσ.pos n).le]
    have hpos := hσ.pos n
    field_simp
  refine ⟨v, by simp [hv, a, hF], hnorm, ?_⟩
  unfold eval
  rw [tsum_eq_sum (s := F) (fun n hn => by simp [hv, a, hn]), hnorm, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hv, show a n = _ from ite_eq_left hn, div_mul_eq_mul_div,
    mul_comm (conj (w ^ n)), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
    div_pow, Complex.ofReal_div, Complex.ofReal_pow (σ n)]

/-- Every normalized zero-free vector can be approximated by a normalized
vector with an interior zero if the reciprocal squares are not summable. -/
theorem near_interior_zero (hσ : SPlus σ) (hd : ¬ Summable (fun n : ℕ => (σ n)⁻¹ ^ 2))
    (u : H) (hu₀ : coeff σ u 0 = 1) (hu : NoZeros σ u) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : H, ‖u - g‖ < ε ∧ coeff σ g 0 = 1 ∧ ∃ z : ℂ, ‖z‖ < 1 ∧ eval σ g z = 0 := by
  obtain ⟨F, r, hF, hr₀, hr₁, hs⟩ := large_circle hd ((1/ε)^2)
  have hb (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) : ‖w‖ < 1 :=
    lt_of_le_of_lt (by simpa using hw : ‖w‖ ≤ r) hr₁
  obtain ⟨w, hw, hmin⟩ := analytic_minimum_on_circle (f := eval σ u) (z := 0) hr₀
    (fun w hw => (analyticAt_eval hσ u w (hb w hw)).differentiableAt.differentiableWithinAt)
    (fun w hw => hu w (hb w hw))
  rw [eval_zero, hu₀, norm_one] at hmin
  have hw₁ := hb w (sphere_subset_closedBall hw)
  have hw' : ‖w‖ = r := by simpa using hw
  obtain ⟨v, hv₀, hv, he⟩ := finite_kernel hσ F hF w
  rw [hw'] at hv
  have hnorm : 1/ε < ‖v‖ := (sq_lt_sq₀ (by positivity) (norm_nonneg v)).mp (hs.trans_eq hv.symm)
  have hvp : 0 < ‖v‖ := lt_trans (by positivity) hnorm
  let c := evaluation hσ w u / ((‖v‖ ^ 2 : ℝ) : ℂ)
  refine ⟨u - c • v, ?_, ?_, w, hw₁, ?_⟩
  · rw [sub_sub_cancel, norm_smul]
    unfold c
    rw [norm_div, evaluation_apply hσ _ hw₁, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), div_mul_eq_mul_div]
    apply (div_lt_iff₀ (sq_pos_of_pos hvp)).mpr
    calc ‖eval σ u w‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hmin hvp.le
         _ < ε * ‖v‖ ^ 2 := by
           have hj := (div_lt_iff₀ hε).mp hnorm
           rw [sq, ← mul_assoc, mul_comm ε]
           exact mul_lt_mul_of_pos_right hj hvp
  · rw [← evaluation_at_zero hσ, map_sub, map_smul, evaluation_at_zero,
      evaluation_at_zero, hu₀, hv₀, smul_zero, sub_zero]
  · rw [← evaluation_apply hσ _ hw₁, map_sub, map_smul, smul_eq_mul,
      evaluation_apply hσ v hw₁, he]
    have hc : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos hvp).ne'
    unfold c
    rw [div_mul_cancel₀ _ hc, sub_self]

/-- Noncyclic normalized zero-free functions are dense among all normalized
zero-free functions when the reciprocal squares have divergent sum.
The witnesses remain noncyclic even for all in-space bounded analytic multiples. -/
theorem dense_noncyclic (hσ : SPlus σ) {Z : H →L[ℂ] H} (hZ : IsZ σ Z)
    (hd : ¬ Summable (fun n : ℕ => (σ n)⁻¹ ^ 2))
    (u : H) (hu₀ : coeff σ u 0 = 1) (hu : NoZeros σ u) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : H, ‖u - f‖ < ε ∧ coeff σ f 0 = 1 ∧ NoZeros σ f ∧ ¬ Cyclic Z f ∧
      (dominatedMultiples (evaluation hσ) f).topologicalClosure ≠ ⊤ := by
  let : CompleteSpace H := @IsClosed.completeSpace_coe _ _ _ _ positive_closed
  have hb (δ : ℝ) (hδ : 0 < δ) : ∃ g : H, ‖u - g‖ < δ ∧ evaluation hσ 0 g = 1 ∧
      ∃ z : ℂ, ‖z‖ < 1 ∧ evaluation hσ z g = 0 := by
    obtain ⟨g, hg, hg₀, z, hz, he⟩ := near_interior_zero hσ hd u hu₀ hu δ hδ
    exact ⟨g, hg, (evaluation_at_zero hσ _).trans hg₀, z, hz, (evaluation_apply hσ _ hz).trans he⟩
  obtain ⟨f, huf, hf₀, hf, ht⟩ := analytic_boundary (evaluation hσ) (analytic_evaluation hσ)
    u ((evaluation_at_zero hσ _).trans hu₀) ((free_iff_evaluation hσ _).mp hu) hb ε hε
  refine ⟨f, huf, (evaluation_at_zero hσ _).symm.trans hf₀, (free_iff_evaluation hσ _).mpr hf, ?_, ht⟩
  intro h
  have hl := Submodule.topologicalClosure_mono
    (orbit_le_dominated (evaluation hσ) Z (evaluation_z hσ hZ) f)
  unfold Cyclic at h
  rw [h] at hl
  exact ht (top_unique hl)

end TI.Hardy

#print axioms TI.Hardy.near_interior_zero
#print axioms TI.Hardy.dense_noncyclic
