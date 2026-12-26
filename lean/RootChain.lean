module

public import HamidPearcy

@[expose] public section

/-!
# A common invariant family from the canonical roots

This statement makes both the root and the quantifiers in the comparison
of powers explicit, without special notation for either.
-/

open Filter Topology
open scoped ENNReal
noncomputable section
namespace TI
open Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The same increasing family works for all operators with a comparison
bound on the sampled powers, with strict growth across every spectral point. -/
theorem root_subsequence_chain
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
  let R := fun j => canonicalRoot (W (k j)) (k j)
  have hR : ∀ j, 0 ≤ R j := fun j => canonicalRoot_nonneg _ _
  have he (j : ℕ) : R j ^ (2 * k j) = star (W (k j)) * W (k j) := by
    rcases (k j).eq_zero_or_pos with he | he
    · rw [he, hw, mul_zero, pow_zero, star_one, one_mul]
    exact canonicalRoot_pow _ _ he
  exact root_power_chain A T hT W hw hs R k hk hR he L ht

end TI

#print axioms TI.root_subsequence_chain
