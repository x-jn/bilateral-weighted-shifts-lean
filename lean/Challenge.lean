module

public import Mathlib

public section

/-!
# Every bilateral weighted shift has a nontrivial hyperinvariant subspace

The first nine statements retain the v2 comparisons. The last ten cover
the spectral criteria, Problem 4.4 and zero-free noncyclic functions.
-/

open scoped ENNReal
open MeasureTheory Filter Topology

namespace BWSRegistry

/-- Shields's Question 23 in coordinates. Individual weights may vanish. -/
theorem shields_question_23 (a : ℤ → ℂ)
    (T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2)
    (hT : ∀ (x : lp (fun _ : ℤ => ℂ) 2) (n : ℤ), T x (n + 1) = a n * x n)
    (hT0 : T ≠ 0) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => ℂ) 2),
      IsClosed (M : Set (lp (fun _ : ℤ => ℂ) 2)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  sorry

/-- Theorem 3 for a complex Hilbert basis indexed by the integers. -/
theorem hilbert_weighted_shift_hyperinvariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ℤ ℂ H) (α : ℤ → ℂ)
    (A : H →L[ℂ] H) (hA : ∀ n, A (b n) = α n • b (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : H →L[ℂ] H, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M := by
  sorry

/-- Theorem 1. The bilinear correlations converge absolutely and vanish at every lag. -/
theorem exists_pair_exact (φ : ℤ → ℝ) (L : ℝ) (hφ : ∀ n, |φ (n + 1) - φ n| ≤ L) :
    let K := Real.sqrt 11 * Real.exp (8 * (L + 2))
    ∃ f y : ℤ → ℂ, f 0 = 1 ∧ y 0 = 1 ∧
      (∀ n : ℤ, ‖f n‖ ≤ K * Real.exp (φ 0 - φ n) / (1 + (n : ℝ) ^ 2)) ∧
      (∀ n : ℤ, ‖y n‖ ≤ K * Real.exp (φ n - φ 0) / (1 + (n : ℝ) ^ 2)) ∧
      ∀ m : ℤ, Summable (fun n : ℤ => ‖f n * y (n + m)‖) ∧
        HasSum (fun n : ℤ => f n * y (n + m)) 0 := by
  sorry

/-- Theorem 3. Unit vectors with dense span and bounded biorthogonal functionals. -/
theorem gbws_hyperinvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (e : ℤ → E) (he : ∀ n, ‖e n‖ = 1)
    (hspan : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (e' : ℤ → E →L[ℂ] ℂ) (hbi : ∀ m n, e' m (e n) = if n = m then 1 else 0)
    (β : ℝ) (hβ : ∀ n, ‖e' n‖ ≤ β)
    (α : ℤ → ℂ) (A : E →L[ℂ] E) (hA : ∀ n, A (e n) = α n • e (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : E →L[ℂ] E, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M := by
  sorry

/-- Theorem 4. Operator weights on finite-dimensional complex fibres, including p = ∞. -/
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
  sorry

/-- Theorem 5. A weighted left action on a locally compact group with regular Haar measure.
The same proper nonzero closed subspace works for every translation. -/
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
  sorry

/-- Remark 13. Finite multiplicity over the real field, with singular weights allowed. -/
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
  sorry

/-- Remark 13. Bounded condition numbers and diagonal similarity in the transitive case. -/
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
  sorry

/-- Remark 17. A nonzero finite-rank operator with uniformly bounded conjugates suffices. -/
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
  sorry

/-- Theorem 18. A common invariant family for all operators satisfying the displayed power bound. -/
theorem root_subsequence_chain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (L : H →L[ℂ] H)
    (ht : ∀ x, Tendsto (fun j => ((star (W (k j)) * W (k j)) ^
      ((2 * (k j : ℝ))⁻¹) : H →L[ℂ] H) x) atTop (𝓝 (L x))) :
    ∃ M : ℝ → Submodule ℂ (lp (fun _ : ℤ => H) p), Monotone M ∧
      (∀ s, IsClosed (M s : Set (lp (fun _ : ℤ => H) p))) ∧
      (∀ s (C : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p),
        (∃ K : ℝ, 0 ≤ K ∧ ∀ j x, ‖(T ^ k j) (C x)‖ ≤ K * ‖(T ^ k j) x‖) →
        ∀ x ∈ M s, C x ∈ M s) ∧
      ∀ s t c : ℝ, s < c → c < t → c ∈ spectrum ℝ L → M s < M t := by
  sorry

/-- Theorem 18. A nonscalar strong root limit suffices even for singular products. -/
theorem root_subsequence_hyperinvariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (L : H →L[ℂ] H)
    (ht : ∀ x, Tendsto (fun j => ((star (W (k j)) * W (k j)) ^
      ((2 * (k j : ℝ))⁻¹) : H →L[ℂ] H) x) atTop (𝓝 (L x)))
    (hL : ∀ t : ℝ, L ≠ algebraMap ℝ (H →L[ℂ] H) t) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => H) p),
      IsClosed (M : Set (lp (fun _ : ℤ => H) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  sorry

/-- Corollary 19. Only the sampled products have to be invertible. -/
theorem log_subsequence_hyperinvariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hu : ∀ j, IsUnit (W (k j)))
    (L : H →L[ℂ] H) (hsa : IsSelfAdjoint L)
    (ht : ∀ x, Tendsto (fun j => ((k j : ℝ)⁻¹ • CFC.log (CFC.abs (W (k j)))) x)
      atTop (𝓝 (L x)))
    (hL : ∀ t : ℝ, L ≠ algebraMap ℝ (H →L[ℂ] H) t) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => H) p),
      IsClosed (M : Set (lp (fun _ : ℤ => H) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  sorry

/-- Corollary 20. The weight assumptions concern the forward half-axis alone. -/
theorem commuting_positive_hyperinvariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (θ : ℝ) (hθ : 0 < θ) (hb : ∀ n : ℕ, algebraMap ℝ (H →L[ℂ] H) θ ≤ A n)
    (hc : ∀ m n : ℕ, Commute (A m) (A n)) (P : H →L[ℂ] H)
    (ht : ∀ x, Tendsto (fun n : ℕ => A n x) atTop (𝓝 (P x)))
    (hP : ∃ a b : ℝ, a ∈ spectrum ℝ P ∧ b ∈ spectrum ℝ P ∧ a < b) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => H) p),
      IsClosed (M : Set (lp (fun _ : ℤ => H) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  sorry

/-- Corollary 21. Problem 4.4 in its original direction with both central identities. -/
theorem hamid_pearcy_problem_4_4 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (P : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2)
    (hT : ∀ x (j : ℤ), T x (j - 1) =
      (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℝ (P n) ⊆ Set.Icc θ 1)
    (hc : ∀ m n, Commute (P m) (P n))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (L x)))
    (hl : θ ∈ spectrum ℝ L) (hu : 1 ∈ spectrum ℝ L) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => H) 2),
      IsClosed (M : Set (lp (fun _ : ℤ => H) 2)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  sorry

/-- Corollary 21. The limiting interval yields a strictly increasing family. -/
theorem hamid_pearcy_chain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (P : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2)
    (hT : ∀ x (j : ℤ), T x (j - 1) =
      (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℝ (P n) ⊆ Set.Icc θ 1)
    (hc : ∀ m n, Commute (P m) (P n))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (L x)))
    (hL : Set.Icc θ 1 ⊆ spectrum ℝ L) :
    ∃ M : ℝ → Submodule ℂ (lp (fun _ : ℤ => H) 2), StrictMonoOn M (Set.Ioo θ 1) ∧
      ∀ r ∈ Set.Ioo θ 1, IsClosed (M r : Set (lp (fun _ : ℤ => H) 2)) ∧
        M r ≠ ⊥ ∧ M r ≠ ⊤ ∧
        ∀ C : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2,
          C ∘L T = T ∘L C → ∀ x ∈ M r, C x ∈ M r := by
  sorry

/-- Theorem 23. One normalized zero-free series, with a positive gap for every polynomial. -/
theorem zero_free_noncyclic (σ : ℕ → ℝ) (hpos : ∀ n, 0 < σ n)
    (hadj : ∃ C : ℝ, (∀ n, σ (n + 1) ≤ C * σ n) ∧ ∀ n, σ n ≤ C * σ (n + 1))
    (hb : Tendsto (fun n : ℕ => (⨆ p : ℕ, σ p / σ (n + p)) ^ (n : ℝ)⁻¹) atTop (𝓝 1))
    (hf : Tendsto (fun n : ℕ => (⨆ p : ℕ, σ (n + p) / σ p) ^ (n : ℝ)⁻¹) atTop (𝓝 1)) :
    ∃ a : ℕ → ℂ, a 0 = 1 ∧ Summable (fun n : ℕ => ‖a n‖ ^ 2 * σ n ^ 2) ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => a n * z ^ n) v) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : Polynomial ℂ, ∃ r : ℝ, δ ≤ r ∧ HasSum
        (fun n : ℕ => ‖(if n = 0 then (1 : ℂ) else 0) -
          ∑ j ∈ Finset.range (n + 1), p.coeff j * a (n - j)‖ ^ 2 * σ n ^ 2) r := by
  sorry

/-- Theorem 24. Even all in-space bounded analytic multiples miss the indicated target. -/
theorem analytic_noncyclic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    (V : ℂ → E →L[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (Z : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (u : E) (hu₀ : V 0 u = 1) (hu : ∀ z : ℂ, ‖z‖ < 1 → V z u ≠ 0) :
    ∃ f : E, V 0 f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤ ∧
      u - (2 : ℂ) • Z u ∉ closure {x : E | ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : ℂ, ‖z‖ < 1 → ‖V z x‖ ≤ C * ‖V z f‖} := by
  sorry

/-- Corollary 25. Division in a proper singly generated space under a backward spectral bound. -/
theorem esterle_division {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (V : ℂ → E →ₗ[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (he : ∀ x y : E, (∀ z : ℂ, ‖z‖ < 1 → V z x = V z y) → x = y)
    (Z T : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (hT : ∀ x z, ‖z‖ < 1 → V z x - V 0 x = z * V z (T x))
    (hs : ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ 1) :
    ∃ f : E, V 0 f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧
      let M := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure
      IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ (∀ x ∈ M, Z x ∈ M) ∧
        ∀ a : ℂ, ‖a‖ < 1 → ∀ x ∈ M, V a x = 0 → ∃ y ∈ M, Z y - a • y = x := by
  sorry

/-- Theorem 27. The closed space of bounded products is hyperinvariant with division. -/
theorem esterle_hyperinvariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (V : ℂ → E →ₗ[ℂ] ℂ)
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
  sorry

end BWSRegistry
