module

public import AnalyticCommutant

@[expose] public section

/-!
# A hyperinvariant subspace with division

We record the larger of the two subspaces obtained from the same zero-free
function. It is the closure of all the bounded analytic multiples lying in E.
-/

noncomputable section
namespace TI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The entire space of in-space bounded products of one f has a proper closure
invariant under the commutant and admitting division at each interior zero. -/
theorem esterle_hyperinvariant [Nontrivial E] (V : ℂ → E →ₗ[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (he : ∀ x y : E, (∀ z : ℂ, ‖z‖ < 1 → V z x = V z y) → x = y)
    (Z T : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (hT : ∀ x z, ‖z‖ < 1 → V z x - V 0 x = z * V z (T x))
    (hs : ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ 1) :
    ∃ f : E, V 0 f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧
      ∃ M : Submodule ℂ E, (M : Set E) = closure {x : E | ∃ K : ℝ, 0 ≤ K ∧
        ∀ z : ℂ, ‖z‖ < 1 → ‖V z x‖ ≤ K * ‖V z f‖} ∧
      IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      (∀ C : E →L[ℂ] E, C ∘L Z = Z ∘L C → ∀ x ∈ M, C x ∈ M) ∧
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
  have hd (a : ℂ) (h : ‖a‖ < 1) (x : E) (hx : W a x = 0) : ∃ y, Z y - a • y = x :=
    division_of_backward V he Z T hZ hT hs a h x ((hW a h x).symm.trans hx)
  obtain ⟨f, hf₀, hfree, _, hout⟩ :=
    analytic_noncyclic W hw Z hwZ u (hw₁ 0 hz₀) (fun z hz => by rw [hw₁ z hz]; simp)
  have hf (z : ℂ) (hz : ‖z‖ < 1) : V z f ≠ 0 := by rw [← hW z hz]; exact hfree z hz
  let M := (dominatedMultiples W f).topologicalClosure
  have hm : f ∈ M := Submodule.le_topologicalClosure _ (self_mem_dominated W f)
  refine ⟨f, (hW 0 hz₀ _).symm.trans hf₀, hf, M, ?_, Submodule.isClosed_topologicalClosure _,
    ?_, ?_, dominated_hyperinvariant W Z hwZ hd u hw₁ f, ?_⟩
  · change closure {x : E | ∃ K : ℝ, 0 ≤ K ∧
        ∀ z : ℂ, ‖z‖ < 1 → ‖W z x‖ ≤ K * ‖W z f‖} = _
    apply congrArg closure
    ext x
    constructor
    · rintro ⟨K, hK, hk⟩
      refine ⟨K, hK, fun z hz => ?_⟩
      simpa only [hW z hz] using hk z hz
    · rintro ⟨K, hK, hk⟩
      refine ⟨K, hK, fun z hz => ?_⟩
      rw [hW z hz, hW z hz]
      exact hk z hz
  · intro h
    rw [h, Submodule.mem_bot] at hm
    exact hf 0 hz₀ (by rw [hm, map_zero])
  · intro h
    apply hout
    change u - (2 : ℂ) • Z u ∈ M
    rw [h]
    exact Submodule.mem_top
  · intro a h x hx hx₀
    have hl := backward_left_inverse V ha he Z T hZ hT
    exact dominated_division W hw Z hwZ f hfree a h (hd a h)
      (shift_factor_closed Z T hl hs a h) x hx ((hW a h x).trans hx₀)

end TI

#print axioms TI.esterle_hyperinvariant
