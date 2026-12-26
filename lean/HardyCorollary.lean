module

public import HardyResult
public import HardyGenerated
public import HardyPolynomial

@[expose] public section

/-!
# The index-one conclusion and an explicit approximation gap

The first two statements use the original Hilbert-space model. The last
statement uses only numerical coefficients, polynomials and convergent sums.
-/

open Filter Topology
noncomputable section
namespace TI
namespace Hardy

/-- The very same vector generates a proper closed invariant subspace
with division, no common zero and algebraic index one. -/
theorem single_generator (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧ ∃ f : H, coeff σ f 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => coeff σ f n * z ^ n) v) ∧
      let N := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure
      IsClosed (N : Set H) ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ZeroFree σ N ∧ Division σ Z N ∧
        ∃ hi : ∀ x ∈ N, Z x ∈ N, Module.rank ℂ (N ⧸ zRange Z N hi) = 1 := by
  obtain ⟨Z, hZ⟩ := exists_shift σ hσ
  obtain ⟨f, hf, hfree, hnc⟩ := exists_noncyclic hσ hZ
  obtain ⟨hbot, hzf, hi⟩ := zeroFree_index_of_generated hσ hZ f hfree
  exact ⟨Z, hZ, f, hf, fun z hz => ⟨eval σ f z, hfree z hz,
    (Summable.of_norm (coeff_summable hσ f z hz)).hasSum⟩,
    Submodule.isClosed_topologicalClosure _, hbot, hnc, hzf, division_of_generated hσ hZ f hfree, hi⟩

/-- Corollary 6 without a representation hypothesis. The former conditional
implication remains available separately as corollary_of_EV58. -/
theorem corollary (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧
      ∃ N : Submodule ℂ H, IsClosed (N : Set H) ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ZeroFree σ N ∧
        ∃ hi : ∀ x ∈ N, Z x ∈ N, Module.rank ℂ (N ⧸ zRange Z N hi) = 1 := by
  obtain ⟨Z, hZ, f, _, _, hc, hb, ht, hz, _, hi⟩ := single_generator σ hσ
  exact ⟨Z, hZ, _, hc, hb, ht, hz, hi⟩

end Hardy

/-- A normalized zero-free series for which polynomial multiples stay a
positive squared distance from the constant one. -/
theorem zero_free_noncyclic (σ : ℕ → ℝ) (hpos : ∀ n, 0 < σ n)
    (hadj : ∃ C : ℝ, (∀ n, σ (n + 1) ≤ C * σ n) ∧ ∀ n, σ n ≤ C * σ (n + 1))
    (hb : Tendsto (fun n : ℕ => (⨆ p : ℕ, σ p / σ (n + p)) ^ (n : ℝ)⁻¹) atTop (𝓝 1))
    (hf : Tendsto (fun n : ℕ => (⨆ p : ℕ, σ (n + p) / σ p) ^ (n : ℝ)⁻¹) atTop (𝓝 1)) :
    ∃ a : ℕ → ℂ, a 0 = 1 ∧ Summable (fun n : ℕ => ‖a n‖ ^ 2 * σ n ^ 2) ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => a n * z ^ n) v) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : Polynomial ℂ, ∃ r : ℝ, δ ≤ r ∧ HasSum
        (fun n : ℕ => ‖(if n = 0 then (1 : ℂ) else 0) -
          ∑ j ∈ Finset.range (n + 1), p.coeff j * a (n - j)‖ ^ 2 * σ n ^ 2) r := by
  have hσ : Hardy.SPlus σ := ⟨hpos, hadj, hb, hf⟩
  obtain ⟨Z, hZ, f, h₀, hz, hnc⟩ := Hardy.zeroFree_noncyclic σ hσ
  exact ⟨Hardy.coeff σ f, h₀, (Hardy.coeff_hasSum hpos f).summable, hz,
    Hardy.polynomial_gap hσ hZ f hnc⟩

end TI

#print axioms TI.Hardy.single_generator
#print axioms TI.Hardy.corollary
#print axioms TI.zero_free_noncyclic
