module

public import FibreShift
public import FibreSimilarity
public import FibreCondition

public section

/-!
# Finite-dimensional fibres and a finite-rank criterion

The three results here correspond to Remarks 13 and 17. The inverse products
are encoded as a second family of continuous linear maps. All coordinate
relations are asserted on the full space, even for the supremum norm.
-/

open scoped ENNReal

namespace TI

/-- Remark 13. The finite multiplicity theorem holds over the real field.
Individual weights may be singular. The coordinate identity is on all vectors. -/
theorem real_finite_multiplicity_hyperinvariant {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] [FiniteDimensional ℝ V]
    (a : ℤ → V →L[ℝ] V)
    (T : lp (fun _ : ℤ => V) p →L[ℝ] lp (fun _ : ℤ => V) p)
    (hT : ∀ (x : lp (fun _ : ℤ => V) p) (n : ℤ), T x (n + 1) = a n (x n))
    (hT0 : T ≠ 0) :
    ∃ M : Submodule ℝ (lp (fun _ : ℤ => V) p),
      IsClosed (M : Set (lp (fun _ : ℤ => V) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => V) p →L[ℝ] lp (fun _ : ℤ => V) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  classical
  have hTs := Scalar.fibre_single a T hT
  have hV : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    apply hT0
    ext x n
    exact Subsingleton.elim _ _
  by_cases hz : ∃ n, ∃ v, v ≠ 0 ∧ a n v = 0
  · -- a singular weight: the kernel of `T`
    obtain ⟨n, v, hv, hav⟩ := hz
    refine Scalar.hasNHS_ker T hT0 (lp.single p n v) (single_ne_zeroV n v hv) ?_
    rw [hTs, hav, lp.single_zero]
  push Not at hz
  have hunit : ∀ n, IsUnit (a n) := by
    intro n
    have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (a n : V →ₗ[ℝ] V) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hne
      exact hz n v hne hv
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  choose a' ha' using hunit
  obtain ⟨U, _, hU⟩ := exists_units a'
  let W : ℤ → V →L[ℝ] V := fun n => (U n : V →L[ℝ] V)
  let W' : ℤ → V →L[ℝ] V := fun n => ((U n)⁻¹ : (V →L[ℝ] V)ˣ)
  have hWW' : ∀ n, W n * W' n = 1 := fun n => Units.mul_inv _
  have hW'W : ∀ n, W' n * W n = 1 := fun n => Units.inv_mul _
  have hWs : ∀ n v, W (n + 1) v = a n (W n v) := by
    intro n v
    have h1 : W (n + 1) = a n * W n := by
      simp only [W]
      rw [hU, Units.val_mul, ha']
    rw [h1]; rfl
  exact Scalar.finite_rank_shift a T hT W W' hWW' hW'W hWs 1 one_ne_zero
    (by infer_instance) ⟨‖(1 : V →L[ℝ] V)‖, fun n => by rw [mul_one, hWW']⟩

/-- Remark 13. On a nonzero finite-dimensional real or complex fibre let
W be the products of the weights with inverses R. Suppose every nonzero
vector and nonzero functional can be paired through an operator with
uniformly bounded conjugates. The products have bounded condition numbers,
and the normalized diagonal map conjugates T to a shift with scalar weights. -/
theorem finite_multiplicity_similarity {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Nontrivial V] [FiniteDimensional 𝕜 V]
    {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (a : ℤ → V →L[𝕜] V)
    (T : lp (fun _ : ℤ => V) p →L[𝕜] lp (fun _ : ℤ => V) p)
    (hT : ∀ (x : lp (fun _ : ℤ => V) p) (n : ℤ), T x (n + 1) = a n (x n))
    (W R : ℤ → V →L[𝕜] V) (hWR : ∀ n, W n * R n = 1) (hRW : ∀ n, R n * W n = 1)
    (hs : ∀ n v, W (n + 1) v = a n (W n v))
    (htrans : ∀ u : V, u ≠ 0 → ∀ φ : V →L[𝕜] 𝕜, φ ≠ 0 →
      ∃ B : V →L[𝕜] V, (∃ K : ℝ, ∀ n, ‖W n * B * R n‖ ≤ K) ∧ φ (B u) ≠ 0) :
    (∃ C : ℝ, ∀ n, ‖W n‖ * ‖R n‖ ≤ C) ∧
    ∃ D : lp (fun _ : ℤ => V) p ≃L[𝕜] lp (fun _ : ℤ => V) p,
      (∀ x n, D x n = ((‖W n‖⁻¹ : ℝ) : 𝕜) • W n (x n)) ∧
      ∀ x (n : ℤ), D.symm (T (D x)) (n + 1) = ((‖W (n + 1)‖ / ‖W n‖ : ℝ) : 𝕜) • x n := by
  have inv (U V' : ℤ → V →L[𝕜] V) (h : ∀ n, U n * V' n = 1) (n : ℤ) (z : V) :
      U n (V' n z) = z :=
    congrArg (fun S : V →L[𝕜] V => S z) (h n)
  have hc := Scalar.fibre_condition W R (inv W R hWR) (inv R W hRW)
    (Scalar.fibreAlgebra W R hWR hRW) (fun _ h => h) htrans
  exact ⟨hc, Scalar.fibre_similarity a T hT W R hWR hRW hs hc⟩

/-- Remark 17. Over the real or complex field let the fibre be any Banach
space. The cumulative products W have individual inverses R. If a nonzero
finite-rank operator F has uniformly bounded conjugates Wₙ F Rₙ, the shift
has a nontrivial closed hyperinvariant subspace. No uniform bound on the
inverse weights is assumed. -/
theorem finite_rank_hyperinvariant {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (a : ℤ → V →L[𝕜] V)
    (T : lp (fun _ : ℤ => V) p →L[𝕜] lp (fun _ : ℤ => V) p)
    (hT : ∀ (x : lp (fun _ : ℤ => V) p) (n : ℤ), T x (n + 1) = a n (x n))
    (W R : ℤ → V →L[𝕜] V) (hWR : ∀ n, W n * R n = 1) (hRW : ∀ n, R n * W n = 1)
    (hs : ∀ n v, W (n + 1) v = a n (W n v))
    (F : V →L[𝕜] V) (hF : F ≠ 0)
    (hfin : FiniteDimensional 𝕜 (LinearMap.range (F : V →ₗ[𝕜] V)))
    (hb : ∃ K : ℝ, ∀ n, ‖W n * F * R n‖ ≤ K) :
    ∃ M : Submodule 𝕜 (lp (fun _ : ℤ => V) p),
      IsClosed (M : Set (lp (fun _ : ℤ => V) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => V) p →L[𝕜] lp (fun _ : ℤ => V) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  exact Scalar.finite_rank_shift a T hT W R hWR hRW hs F hF hfin hb

end TI

#print axioms TI.real_finite_multiplicity_hyperinvariant
#print axioms TI.finite_multiplicity_similarity
#print axioms TI.finite_rank_hyperinvariant
