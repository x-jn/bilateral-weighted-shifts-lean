module

public import AnalyticResult
public import BackwardResolvent
public import ClosedOrbit

@[expose] public section

/-!
# A singly generated division subspace for analytic Banach spaces

These hypotheses include the spaces of Definition 3.1 in Esterle (2021).
Only the backward shift needs its spectrum bounded by one. The analytic
realization is faithful and point evaluations are initially algebraic.
-/

open Filter Topology
noncomputable section
namespace TI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The backward resolvent gives a bounded left inverse at every interior point. -/
theorem shift_factor_closed (Z T : E →L[ℂ] E) (h : ∀ x, T (Z x) = x)
    (hs : ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ 1) (a : ℂ) (ha : ‖a‖ < 1) :
    IsClosedMap (Z - a • (1 : E →L[ℂ] E)) := by
  obtain ⟨U, hU⟩ := backward_resolvent T hs a ha
  let D := Z - a • (1 : E →L[ℂ] E)
  let R : E →L[ℂ] E := ↑(U⁻¹) * T
  have hTZ : T * Z = 1 := ContinuousLinearMap.ext h
  have hid : R * D = 1 := by
    unfold R D
    rw [mul_assoc, mul_sub, hTZ, mul_smul_comm, mul_one, ← hU]
    exact U.inv_val
  have hl : AntilipschitzWith ‖R‖₊ D := by
    apply D.antilipschitz_of_bound
    intro x
    have hx : R (D x) = x := congrArg (fun F : E →L[ℂ] E => F x) hid
    have hle := R.le_opNorm (D x)
    rw [hx] at hle
    exact hle
  exact (hl.isClosedEmbedding D.uniformContinuous).isClosedMap

/-- Existence of a proper singly generated closed invariant subspace with
division at every point of the disc, under the two shift identities. -/
theorem esterle_division [Nontrivial E] (V : ℂ → E →ₗ[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (he : ∀ x y : E, (∀ z : ℂ, ‖z‖ < 1 → V z x = V z y) → x = y)
    (Z T : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (hT : ∀ x z, ‖z‖ < 1 → V z x - V 0 x = z * V z (T x))
    (hs : ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ 1) :
    ∃ f : E, V 0 f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧
      let M := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure
      IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ (∀ x ∈ M, Z x ∈ M) ∧
        ∀ a : ℂ, ‖a‖ < 1 → ∀ x ∈ M, V a x = 0 → ∃ y ∈ M, Z y - a • y = x := by
  obtain ⟨⟨u, hu⟩, W, hW⟩ := backward_evaluations V he Z T hZ hT hs
  have hz₀ : ‖(0 : ℂ)‖ < 1 := by simp
  have hw (x : E) (z : ℂ) (hz : ‖z‖ < 1) : AnalyticAt ℂ (fun w => W w x) z := by
    apply (ha x z hz).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (by simpa using hz : z ∈ Metric.ball (0 : ℂ) 1)] with w hw
    exact (hW w (by simpa using hw) x).symm
  have hwZ (x : E) (z : ℂ) (hz : ‖z‖ < 1) : W z (Z x) = z * W z x := by
    rw [hW z hz, hW z hz, hZ _ _ hz]
  have hw₁ (z : ℂ) (hz : ‖z‖ < 1) : W z u = 1 := (hW z hz u).trans (hu z hz)
  obtain ⟨f, hf₀, hfree, hnc, _⟩ :=
    analytic_noncyclic W hw Z hwZ u (hw₁ 0 hz₀) (fun z hz => by rw [hw₁ z hz]; simp)
  have hf (z : ℂ) (hz : ‖z‖ < 1) : V z f ≠ 0 := by rw [← hW z hz]; exact hfree z hz
  refine ⟨f, (hW 0 hz₀ f).symm.trans hf₀, hf, Submodule.isClosed_topologicalClosure _,
    ?_, hnc, orbit_invariant Z f, ?_⟩
  · intro hm
    have hmem : (Z ^ 0) f ∈
        (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, rfl⟩)
    rw [hm, Submodule.mem_bot, pow_zero] at hmem
    change f = 0 at hmem
    exact hf 0 hz₀ (by rw [hmem, map_zero])
  · intro a ha'
    have hl := backward_left_inverse V ha he Z T hZ hT
    exact orbit_division Z f a (shift_factor_closed Z T hl hs a ha') (V a)
      (fun y => hZ y a ha') (hf a ha')

end TI

#print axioms TI.shift_factor_closed
#print axioms TI.esterle_division
