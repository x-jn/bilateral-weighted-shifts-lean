module

public import AnalyticResult

@[expose] public section

/-!
# Relative boundary of the normalized zero-free set

An unbounded quotient gives arbitrarily small normalized perturbations
with a zero. Together with the variational construction this identifies
the closure of the strong obstruction exactly.
-/

noncomputable section
namespace TI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A single vector not dominated by f forces zeros in every normalized
neighborhood of f. The implication uses only linearity of evaluation. -/
theorem zeros_of_not_dominated (V : ℂ → E →L[ℂ] ℂ)
    (f : E) (hf₀ : V 0 f = 1) (h : dominatedMultiples V f ≠ ⊤) :
    ∀ ε : ℝ, 0 < ε → ∃ g : E, ‖f - g‖ < ε ∧ V 0 g = 1 ∧ ∃ z : ℂ, ‖z‖ < 1 ∧ V z g = 0 := by
  let D := dominatedMultiples V f
  obtain ⟨p, h₀, hp⟩ : ∃ p, V 0 p = 0 ∧ p ∉ D := by
    by_contra! hn
    apply h
    apply top_unique
    intro x _
    have hm : x - V 0 x • f ∈ D :=
      hn _ (by rw [map_sub, map_smul, hf₀, smul_eq_mul, mul_one, sub_self])
    simpa only [sub_add_cancel] using D.add_mem hm (D.smul_mem (V 0 x) (self_mem_dominated V f))
  intro ε hε
  obtain ⟨z, hz, hlt⟩ : ∃ z : ℂ, ‖z‖ < 1 ∧ ‖p‖ / ε * ‖V z f‖ < ‖V z p‖ := by
    by_contra! hn
    exact hp ⟨‖p‖ / ε, by positivity, hn⟩
  have hpz := (show 0 ≤ ‖p‖ / ε * ‖V z f‖ by positivity).trans_lt hlt
  let c := V z f / V z p
  refine ⟨f - c • p, ?_, ?_, z, hz, ?_⟩
  · rw [sub_sub_cancel, norm_smul, show c = _ from rfl, norm_div, div_mul_eq_mul_div,
      div_lt_iff₀ hpz]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hε] at hlt
    simpa only [mul_comm] using hlt
  · rw [map_sub, map_smul, h₀, smul_zero, sub_zero, hf₀]
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hpz), sub_self]

/-- Within the normalized zero-free set the closure of the vectors with
nondense bounded multiples is exactly the relative boundary. -/
theorem analytic_boundary_iff [CompleteSpace E] (V : ℂ → E →L[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (u : E) (hu₀ : V 0 u = 1) (hu : ∀ z : ℂ, ‖z‖ < 1 → V z u ≠ 0) :
    (∀ ε : ℝ, 0 < ε → ∃ g : E, ‖u - g‖ < ε ∧ V 0 g = 1 ∧
      ∃ z : ℂ, ‖z‖ < 1 ∧ V z g = 0) ↔
    (∀ ε : ℝ, 0 < ε → ∃ f : E, ‖u - f‖ < ε ∧ V 0 f = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧ (dominatedMultiples V f).topologicalClosure ≠ ⊤) := by
  refine ⟨analytic_boundary V ha u hu₀ hu, ?_⟩
  intro h ε hε
  obtain ⟨f, hf, hf₀, _, hn⟩ := h _ (half_pos hε)
  have hne : dominatedMultiples V f ≠ ⊤ := by
    intro he
    exact hn (top_unique (he ▸ (dominatedMultiples V f).le_topologicalClosure))
  obtain ⟨g, hg, hg₀, hz⟩ := zeros_of_not_dominated V f hf₀ hne _ (half_pos hε)
  refine ⟨g, ?_, hg₀, hz⟩
  linarith [norm_sub_le_norm_sub_add_norm_sub u f g]

end TI

#print axioms TI.zeros_of_not_dominated
#print axioms TI.analytic_boundary_iff
