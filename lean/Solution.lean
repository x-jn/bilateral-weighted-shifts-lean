module

public import FibreResults

public section

/-!
# Hyperinvariant subspaces and weighted translations

The proofs use the coordinate and Hilbert basis formulations, the exact sequence
bounds and the operator theorems proved in the project. In Theorem 5 the measure
with density wᵖ unfolds the weighted space used in the proof.
-/

open scoped ENNReal
open MeasureTheory

namespace BWSRegistry

theorem shields_question_23 (a : ℤ → ℂ)
    (T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2)
    (hT : ∀ (x : lp (fun _ : ℤ => ℂ) 2) (n : ℤ), T x (n + 1) = a n * x n)
    (hT0 : T ≠ 0) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => ℂ) 2),
      IsClosed (M : Set (lp (fun _ : ℤ => ℂ) 2)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  exact TI.shields_question_23 a T hT hT0

theorem hilbert_weighted_shift_hyperinvariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ℤ ℂ H) (α : ℤ → ℂ)
    (A : H →L[ℂ] H) (hA : ∀ n, A (b n) = α n • b (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : H →L[ℂ] H, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M := by
  exact TI.hilbert_weighted_shift_hyperinvariant b α A hA hA0

theorem exists_pair_exact (φ : ℤ → ℝ) (L : ℝ) (hφ : ∀ n, |φ (n + 1) - φ n| ≤ L) :
    let K := Real.sqrt 11 * Real.exp (8 * (L + 2))
    ∃ f y : ℤ → ℂ, f 0 = 1 ∧ y 0 = 1 ∧
      (∀ n : ℤ, ‖f n‖ ≤ K * Real.exp (φ 0 - φ n) / (1 + (n : ℝ) ^ 2)) ∧
      (∀ n : ℤ, ‖y n‖ ≤ K * Real.exp (φ n - φ 0) / (1 + (n : ℝ) ^ 2)) ∧
      ∀ m : ℤ, Summable (fun n : ℤ => ‖f n * y (n + m)‖) ∧
        HasSum (fun n : ℤ => f n * y (n + m)) 0 := by
  exact TI.exists_pair_exact φ L hφ

theorem gbws_hyperinvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (e : ℤ → E) (he : ∀ n, ‖e n‖ = 1)
    (hspan : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (e' : ℤ → E →L[ℂ] ℂ) (hbi : ∀ m n, e' m (e n) = if n = m then 1 else 0)
    (β : ℝ) (hβ : ∀ n, ‖e' n‖ ≤ β)
    (α : ℤ → ℂ) (A : E →L[ℂ] E) (hA : ∀ n, A (e n) = α n • e (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : E →L[ℂ] E, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M := by
  exact TI.gbws_hyperinvariant e he hspan e' hbi β hβ α A hA hA0

theorem finite_multiplicity_hyperinvariant {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] [FiniteDimensional ℂ V]
    (a : ℤ → V →L[ℂ] V)
    (T : lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p)
    (hT : ∀ (x : lp (fun _ : ℤ => V) p) (n : ℤ), T x (n + 1) = a n (x n))
    (hT0 : T ≠ 0) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => V) p),
      IsClosed (M : Set (lp (fun _ : ℤ => V) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  exact TI.finite_multiplicity_hyperinvariant a T hT hT0

theorem lcg_left_action {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [Nontrivial G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ)
    (hw : ∀ x, 0 < w x) (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (w x) ^ p.toReal)
    ∃ L : G → Lp ℂ p ν →L[ℂ] Lp ℂ p ν,
      (∀ s F, L s F =ᵐ[μ] fun x => F (s⁻¹ * x)) ∧
      (∀ s C, (∀ x, w (s * x) ≤ C * w x) → ‖L s‖ ≤ C) ∧
      L 1 = ContinuousLinearMap.id ℂ (Lp ℂ p ν) ∧ (∀ s t, L s ∘L L t = L (s * t)) ∧
      ∃ M : Submodule ℂ (Lp ℂ p ν), IsClosed (M : Set (Lp ℂ p ν)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ s, L s '' (M : Set (Lp ℂ p ν)) = M := by
  exact TI.lcg_left_action μ p hp w hw hwm hwK hW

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
  exact TI.real_finite_multiplicity_hyperinvariant a T hT hT0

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
  exact TI.finite_multiplicity_similarity a T hT W R hWR hRW hs htrans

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
  exact TI.finite_rank_hyperinvariant a T hT W R hWR hRW hs F hF hfin hb

end BWSRegistry
