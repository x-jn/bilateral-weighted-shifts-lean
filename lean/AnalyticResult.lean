module

public import AnalyticClosed
public import AnalyticOrbit
public import Variational

@[expose] public section

/-!
# Zero-free noncyclic vectors in Banach spaces of analytic functions

Only pointwise bounded evaluations, analyticity and a single normalized
zero-free vector are required for the separation theorem. Multiplication
by z is used to supply an exterior point and to identify the polynomial orbit.
-/

open Filter Topology
noncomputable section
namespace TI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- For any normalized target having a zero, find a normalized zero-free
vector whose dominated multiples miss that target by a quantitative margin. -/
theorem analytic_separation (V : ℂ → E →L[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (u : E) (hu₀ : V 0 u = 1) (hu : ∀ z : ℂ, ‖z‖ < 1 → V z u ≠ 0)
    (g : E) (hg₀ : V 0 g = 1) (hg : ∃ z : ℂ, ‖z‖ < 1 ∧ V z g = 0) :
    ∃ f : E, V 0 f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧ ‖f - g‖ ≤ ‖u - g‖ ∧
      g ∉ (dominatedMultiples V f).topologicalClosure ∧
      ∀ x ∈ (dominatedMultiples V f).topologicalClosure, V 0 x = 1 → ‖f - g‖ ≤ 3 * ‖x - g‖ := by
  obtain ⟨f, ⟨hf₀, hf⟩, hd, hv⟩ :=
    variational_distance _ (isClosed_normalized_free V ha) u g ⟨hu₀, hu⟩
  simp only [dist_eq_norm] at hd hv
  have hne : f ≠ g := by
    obtain ⟨z, hz, he⟩ := hg
    rintro rfl
    exact hf z hz he
  exact ⟨f, hf₀, hf, hd, target_outside_dominated V g f hg₀ hf₀ hf hne
    (fun y h₀ h => hv y ⟨h₀, h⟩), fun _ hx hx₀ =>
      variation_separation V g f hf₀ hf (fun y h₀ h => hv y ⟨h₀, h⟩) hx hx₀⟩

/-- The strong obstruction to cyclicity is dense on the relative boundary
of the normalized zero-free set in the hyperplane of constant term one. -/
theorem analytic_boundary (V : ℂ → E →L[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (u : E) (hu₀ : V 0 u = 1) (hu : ∀ z : ℂ, ‖z‖ < 1 → V z u ≠ 0)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ g : E, ‖u - g‖ < ε ∧ V 0 g = 1 ∧
      ∃ z : ℂ, ‖z‖ < 1 ∧ V z g = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ f : E, ‖u - f‖ < ε ∧ V 0 f = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧ (dominatedMultiples V f).topologicalClosure ≠ ⊤ := by
  intro ε hε
  obtain ⟨g, hd, hg₀, hg⟩ := hb (ε/2) (half_pos hε)
  obtain ⟨f, hf₀, hf, hfg, hout, _⟩ := analytic_separation V ha u hu₀ hu g hg₀ hg
  refine ⟨f, ?_, hf₀, hf, fun ht => hout (ht.symm ▸ Submodule.mem_top)⟩
  calc ‖u - f‖ ≤ ‖u - g‖ + ‖g - f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ < ε := by rw [norm_sub_rev g f]; linarith

/-- A single normalized zero-free vector in a Banach space of analytic functions
with continuous evaluations and bounded multiplication by z guarantees
a normalized zero-free vector with proper closed polynomial orbit span. -/
theorem analytic_noncyclic (V : ℂ → E →L[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (Z : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (u : E) (hu₀ : V 0 u = 1) (hu : ∀ z : ℂ, ‖z‖ < 1 → V z u ≠ 0) :
    ∃ f : E, V 0 f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤ ∧
      u - (2 : ℂ) • Z u ∉ closure {x : E | ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : ℂ, ‖z‖ < 1 → ‖V z x‖ ≤ C * ‖V z f‖} := by
  let g := u - (2 : ℂ) • Z u
  have hg₀ : V 0 g = 1 := by
    unfold g
    rw [map_sub, map_smul, hu₀, hZ u 0 (by simp), zero_mul, smul_zero, sub_zero]
  have hg : ∃ z : ℂ, ‖z‖ < 1 ∧ V z g = 0 := by
    have hh : ‖(1/2 : ℂ)‖ < 1 := by norm_num
    refine ⟨_, hh, ?_⟩
    unfold g
    rw [map_sub, map_smul, hZ u _ hh, smul_eq_mul]
    ring
  obtain ⟨f, hf₀, hf, _, hout, _⟩ := analytic_separation V ha u hu₀ hu g hg₀ hg
  refine ⟨f, hf₀, hf, ?_, hout⟩
  intro ht
  apply hout
  have hl := Submodule.topologicalClosure_mono (orbit_le_dominated V Z hZ f)
  rw [ht] at hl
  exact hl Submodule.mem_top

end TI

#print axioms TI.analytic_separation
#print axioms TI.analytic_boundary
#print axioms TI.analytic_noncyclic
