module

public import Mathlib

@[expose] public section

/-!
# A separation estimate from small zero-free variations

Here V gives the point evaluations. No assumption of compactness,
reflexivity or analyticity is needed for the variation step itself.
-/

noncomputable section
namespace TI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Vectors whose modulus on the disc is bounded by a constant times
that of f. When f is zero-free and the functions analytic, these are the
products of f by bounded analytic functions that belong to the space. -/
def dominatedMultiples (V : ℂ → E →L[ℂ] ℂ) (f : E) : Submodule ℂ E where
  carrier := {x | ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ < 1 → ‖V z x‖ ≤ C * ‖V z f‖}
  zero_mem' := ⟨0, le_rfl, fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨A, hA, hx⟩ ⟨B, hB, hy⟩
    refine ⟨A+B, add_nonneg hA hB, fun z hz => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx z hz) (hy z hz))
  smul_mem' := by
    rintro c x ⟨A, hA, hx⟩
    refine ⟨‖c‖ * A, mul_nonneg (norm_nonneg _) hA, fun z hz => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx z hz) (norm_nonneg _)

theorem self_mem_dominated (V : ℂ → E →L[ℂ] ℂ) (f : E) : f ∈ dominatedMultiples V f :=
  ⟨1, zero_le_one, fun _ _ => by rw [one_mul]⟩

/-- Polynomial multiples lie in the subspace of dominated vectors. -/
theorem orbit_le_dominated (V : ℂ → E →L[ℂ] ℂ) (Z : E →L[ℂ] E)
    (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x) (f : E) :
    Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f) ≤ dominatedMultiples V f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  refine ⟨1, zero_le_one, fun z hz => ?_⟩
  rw [one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    change ‖V z ((Z ^ (n+1)) f)‖ ≤ _
    rw [pow_succ']
    change ‖V z (Z ((Z ^ n) f))‖ ≤ _
    rw [hZ _ _ hz, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans ih

private lemma small_step (V : ℂ → E →L[ℂ] ℂ) {f : E}
    (hf : ∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) {p : E} (hp : p ∈ dominatedMultiples V f) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → V z (f + (t : ℂ) • p) ≠ 0 := by
  obtain ⟨C, hC, hb⟩ := hp
  let t := (C + 1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left hC)
  have htC : t * C < 1 := by
    rw [show t = (C+1)⁻¹ from rfl, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact lt_add_one C
  refine ⟨t, ht, ht', ?_⟩
  intro z hz he
  rw [map_add, map_smul, smul_eq_mul, add_eq_zero_iff_eq_neg] at he
  have hlt : ‖(t : ℂ) * V z p‖ < ‖V z f‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (hb z hz) ht.le).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (hf z hz)) htC
  have hnorm := congrArg norm he
  rw [norm_neg] at hnorm
  exact hlt.ne hnorm.symm

private lemma convex_comparison (c : ℝ) (hc : 0 ≤ c) (u p : E) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h : ‖u‖ ≤ ‖u + (t : ℂ) • p‖ + c * ‖(t : ℂ) • p‖) :
    (1-c) * ‖u‖ ≤ (1+c) * ‖u + p‖ := by
  have he : u + (t : ℂ) • p = ((1-t : ℝ) : ℂ) • u + (t : ℂ) • (u + p) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_add]
    abel
  rw [he] at h
  have hle := h.trans (add_le_add_left (norm_add_le _ _) _)
  rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ht'), Real.norm_of_nonneg ht.le] at hle
  have hu : ‖u‖ ≤ ‖u + p‖ + c * ‖p‖ := by
    apply le_of_mul_le_mul_left _ ht
    linarith
  have hp : ‖p‖ ≤ ‖u + p‖ + ‖u‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (u + p) u
  linarith [mul_le_mul_of_nonneg_left hp hc]

/-- A variational inequality at a normalized zero-free vector gives
a lower bound on distance to every normalized limit of dominated multiples. -/
theorem variation_estimate (c : ℝ) (hc₀ : 0 ≤ c) (V : ℂ → E →L[ℂ] ℂ) (g f : E) (hf₀ : V 0 f = 1)
    (hf : ∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0)
    (hmin : ∀ y : E, V 0 y = 1 → (∀ z : ℂ, ‖z‖ < 1 → V z y ≠ 0) →
      ‖f - g‖ ≤ ‖y - g‖ + c * ‖y - f‖)
    {x : E} (hx : x ∈ (dominatedMultiples V f).topologicalClosure) (hx₀ : V 0 x = 1) :
    (1-c) * ‖f - g‖ ≤ (1+c) * ‖x - g‖ := by
  let F : E → E := fun y => y - V 0 y • f
  have hF : Continuous F := by unfold F; fun_prop
  have hc : IsClosed {y : E | (1-c) * ‖f-g‖ ≤ (1+c) * ‖f-g+F y‖} :=
    isClosed_le continuous_const (continuous_const.mul (continuous_const.add hF).norm)
  have hsub : (dominatedMultiples V f : Set E) ⊆ {y : E | (1-c) * ‖f-g‖ ≤ (1+c) * ‖f-g+F y‖} := by
    intro y hy
    have hm : F y ∈ dominatedMultiples V f := (dominatedMultiples V f).sub_mem hy
      ((dominatedMultiples V f).smul_mem _ (self_mem_dominated V f))
    obtain ⟨t, ht, ht', hfree⟩ := small_step V hf hm
    refine convex_comparison c hc₀ (f - g) (F y) ht ht' ?_
    have h₀ : V 0 (f + (t : ℂ) • F y) = 1 := by
      unfold F
      rw [map_add, map_smul, map_sub, map_smul, hf₀, smul_eq_mul (V 0 y), mul_one,
        sub_self, smul_zero, add_zero]
    have h := hmin _ h₀ hfree
    rw [add_sub_cancel_left, ← sub_add_eq_add_sub] at h
    exact h
  have hh : (1-c) * ‖f-g‖ ≤ (1+c) * ‖f-g+F x‖ := closure_minimal hsub hc hx
  rwa [show F x = x - f by simp [F, hx₀], show f - g + (x - f) = x - g by abel] at hh

/-- The estimate at error coefficient one half. -/
theorem variation_separation (V : ℂ → E →L[ℂ] ℂ) (g f : E) (hf₀ : V 0 f = 1)
    (hf : ∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0)
    (hmin : ∀ y : E, V 0 y = 1 → (∀ z : ℂ, ‖z‖ < 1 → V z y ≠ 0) →
      ‖f - g‖ ≤ ‖y - g‖ + (1/2 : ℝ) * ‖y - f‖)
    {x : E} (hx : x ∈ (dominatedMultiples V f).topologicalClosure) (hx₀ : V 0 x = 1) :
    ‖f - g‖ ≤ 3 * ‖x - g‖ := by
  have h := variation_estimate (1/2) (by norm_num) V g f hf₀ hf hmin hx hx₀
  linarith

/-- The target lies outside the closure of all bounded analytic multiples
of the variational point belonging to the space. -/
theorem target_outside_dominated (V : ℂ → E →L[ℂ] ℂ) (g f : E) (hg₀ : V 0 g = 1)
    (hf₀ : V 0 f = 1) (hf : ∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) (hne : f ≠ g)
    (hmin : ∀ y : E, V 0 y = 1 → (∀ z : ℂ, ‖z‖ < 1 → V z y ≠ 0) →
      ‖f - g‖ ≤ ‖y - g‖ + (1/2 : ℝ) * ‖y - f‖) :
    g ∉ (dominatedMultiples V f).topologicalClosure := by
  intro h
  have hh := variation_separation V g f hf₀ hf hmin h hg₀
  rw [sub_self, norm_zero, mul_zero] at hh
  exact (not_le_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) hh

end TI

#print axioms TI.variation_estimate
#print axioms TI.variation_separation
#print axioms TI.target_outside_dominated
