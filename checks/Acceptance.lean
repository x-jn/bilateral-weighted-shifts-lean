module

import Solution
import ShiftEquivalence
import HPExample
import HardyCertificate
import HardyBoundary
import AnalyticBoundary
import Commutant
import HardyCommutant
import AnalyticIndex

/-!
# Independent applications for the third revision

From lean/ run lake env lean -DwarningAsError=true ../checks/Acceptance.lean.
This file imports proofs only. It is not a dependency of any proof.
-/

open Filter Topology
open scoped ENNReal
noncomputable section

section OperatorWeights

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

-- Build the actual representative and extract two nested subspaces.
example (P : ℤ → H →L[ℂ] H) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℝ (P n) ⊆ Set.Icc θ 1)
    (hc : ∀ m n, Commute (P m) (P n))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (L x)))
    (hL : spectrum ℝ L = Set.Icc θ 1) :
    ∃ T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2,
      (∀ x (j : ℤ), T x (j - 1) =
        (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j)) ∧
      TI.HasNHS T ∧ ∃ M N : Submodule ℂ (lp (fun _ : ℤ => H) 2),
        M ≠ ⊥ ∧ M < N ∧ N ≠ ⊤ ∧
        ∀ C : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2, C ∘L T = T ∘L C →
          (∀ x ∈ M, C x ∈ M) ∧ ∀ x ∈ N, C x ∈ N := by
  obtain ⟨T, hT⟩ := TI.hamid_pearcy_operator P θ hp hb
  have hi := BWSRegistry.hamid_pearcy_problem_4_4 P T hT θ hθ hθ1 hp hb hc L ht
    (by rw [hL]; exact ⟨le_rfl, hθ1.le⟩) (by rw [hL]; exact ⟨hθ1.le, le_rfl⟩)
  obtain ⟨F, hmono, hF⟩ := BWSRegistry.hamid_pearcy_chain P T hT θ hθ hθ1 hp hb hc L ht hL.ge
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hθ1
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hb₁
  have ha : a ∈ Set.Ioo θ 1 := ⟨ha₁, ha₂.trans hb₂⟩
  have hb' : b ∈ Set.Ioo θ 1 := ⟨hb₁, hb₂⟩
  obtain ⟨_, h0, _, hA⟩ := hF a ha
  obtain ⟨_, _, h1, hB⟩ := hF b hb'
  exact ⟨T, hT, hi, F a, F b, h0, hmono ha hb' ha₂, h1,
    fun C hC => ⟨hA C hC, hB C hC⟩⟩

-- Definition 2.2 also allows a unitarily equivalent operator.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] lp (fun _ : ℤ => H) 2)
    (P : ℤ → H →L[ℂ] H)
    (T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2)
    (hT : ∀ x (j : ℤ), T x (j - 1) =
      (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℂ (P n) ⊆ Complex.ofReal '' Set.Icc θ 1)
    (hc : ∀ m n, Commute (P m) (P n))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (L x)))
    (hL : spectrum ℂ L = Complex.ofReal '' Set.Icc θ 1)
    (hU : ∀ x, U (S x) = T (U x)) : TI.HasNHS S := by
  exact TI.hyperinvariant_of_intertwining S T U.toContinuousLinearEquiv.toContinuousLinearMap
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap U.symm_apply_apply U.apply_symm_apply hU
    (TI.hamid_pearcy_complex P T hT θ hθ hθ1 hp hb hc L ht hL)

-- Transport strict inclusion as well as nontriviality.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] lp (fun _ : ℤ => H) 2)
    (P : ℤ → H →L[ℂ] H)
    (T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2)
    (hT : ∀ x (j : ℤ), T x (j - 1) =
      (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℂ (P n) ⊆ Complex.ofReal '' Set.Icc θ 1)
    (hc : ∀ m n, Commute (P m) (P n))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (L x)))
    (hL : spectrum ℂ L = Complex.ofReal '' Set.Icc θ 1)
    (hU : ∀ x, U (S x) = T (U x)) :
    ∃ M : ℝ → Submodule ℂ E, StrictMonoOn M (Set.Ioo θ 1) ∧
      ∀ r ∈ Set.Ioo θ 1, M r ≠ ⊥ ∧ M r ≠ ⊤ := by
  obtain ⟨M, ho, hm⟩ :=
    TI.hamid_pearcy_unitary_chain S U P T hT θ hθ hθ1 hp hb hc L ht hL hU
  exact ⟨M, ho, fun r hr => ⟨(hm r hr).2.1, (hm r hr).2.2.1⟩⟩

-- Invertibility propagates in the specified order. Only use positive times.
example (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (hu : ∀ n : ℤ, IsUnit (A n)) (L : H →L[ℂ] H) (hsa : IsSelfAdjoint L)
    (ht : ∀ x, Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ • CFC.log (CFC.abs (W n))) x)
      atTop (𝓝 (L x)))
    (hL : ∀ t : ℝ, L ≠ algebraMap ℝ (H →L[ℂ] H) t) : TI.HasNHS T := by
  have hW (n : ℕ) : IsUnit (W n) := by
    induction n with
    | zero => rw [hw]; exact isUnit_one
    | succ n ih => rw [hs]; exact (hu n).mul ih
  exact BWSRegistry.log_subsequence_hyperinvariant A T hT W hw hs (fun n => n + 1)
    (tendsto_add_atTop_nat 1) (fun j => hW (j+1)) L hsa
    (fun x => (ht x).comp (tendsto_add_atTop_nat 1)) hL

-- The root criterion at the supremum-norm endpoint.
example (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) ∞ →L[ℂ] lp (fun _ : ℤ => H) ∞)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (L : H →L[ℂ] H)
    (ht : ∀ x, Tendsto (fun j => ((star (W (k j)) * W (k j)) ^
      ((2 * (k j : ℝ))⁻¹) : H →L[ℂ] H) x) atTop (𝓝 (L x)))
    (hL : ∀ t : ℝ, L ≠ algebraMap ℝ (H →L[ℂ] H) t) : TI.HasNHS T :=
  BWSRegistry.root_subsequence_hyperinvariant A T hT W hw hs k hk L ht hL

end OperatorWeights

section FunctionSpaces
open TI.Hardy

-- The same series is nonzero everywhere and misses the constant one
-- by a strictly positive squared distance, including the zero polynomial.
example (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ a : ℕ → ℂ, a 0 = 1 ∧ Summable (fun n : ℕ => ‖a n‖ ^ 2 * σ n ^ 2) ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => a n * z ^ n) v) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : Polynomial ℂ, ∃ r : ℝ, δ ≤ r ∧ HasSum
        (fun n : ℕ => ‖(if n = 0 then (1 : ℂ) else 0) -
          ∑ j ∈ Finset.range (n + 1), p.coeff j * a (n - j)‖ ^ 2 * σ n ^ 2) r :=
  BWSRegistry.zero_free_noncyclic σ hσ.pos hσ.adjacent hσ.backward_root hσ.forward_root

-- A nonvacuous instance with no hypotheses at all.
example : ∃ Z : H →L[ℂ] H, IsZ (fun _ => 1) Z ∧ ∃ f : H,
    coeff (fun _ => 1) f 0 = 1 ∧ NoZeros (fun _ => 1) f ∧ ¬ Cyclic Z f := by
  have hσ : SPlus (fun _ => 1) := by
    refine ⟨fun _ => one_pos, ⟨1, by simp, by simp⟩, ?_, ?_⟩
    · simp [backward]
    · simp
  obtain ⟨Z, hZ⟩ := TI.Hardy.exists_shift _ hσ
  exact ⟨Z, hZ, exists_noncyclic hσ hZ⟩

-- No representation or intersection premise. Both zero-freeness of f
-- and division in its own proper closed space are used here.
example (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧ ∃ f : H, coeff σ f 0 = 1 ∧ NoZeros σ f ∧
      ¬ Cyclic Z f ∧ Division σ Z
        (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure := by
  obtain ⟨Z, hZ, f, hf, hz, _, _, hn, _, hd, _⟩ := single_generator σ hσ
  refine ⟨Z, hZ, f, hf, ?_, hn, hd⟩
  intro z h
  obtain ⟨a, ha, hs⟩ := hz z h
  unfold eval
  rw [hs.tsum_eq]
  exact ha

-- An annihilator for all nonnegative shifts, using the stronger functional.
example (σ : ℕ → ℝ) (hσ : SPlus σ) (Z : H →L[ℂ] H) (hZ : IsZ σ Z)
    (g : H) (hg : coeff σ g 0 = 1) (hz : ¬ NoZeros σ g) :
    ∃ (f : H) (L : H →L[ℂ] ℂ), coeff σ f 0 = 1 ∧ NoZeros σ f ∧
      L ≠ 0 ∧ ∀ n : ℕ, L ((Z ^ n) f) = 0 := by
  obtain ⟨f, L, hf, hfree, _, _, _, hL, hann⟩ := closest_functional hσ g hg hz
  refine ⟨f, L, hf, hfree, hL, fun n => hann _ (Submodule.le_topologicalClosure _ ?_)⟩
  apply TI.orbit_le_dominated (evaluation hσ) Z (evaluation_z hσ hZ) f
  exact Submodule.subset_span ⟨n, rfl⟩

-- Use the same generator against a completely arbitrary commuting C.
example (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧ ∃ f : H, coeff σ f 0 = 1 ∧ NoZeros σ f ∧
      ¬ Cyclic Z f ∧ ∀ C : H →L[ℂ] H, C ∘L Z = Z ∘L C →
        C f ∈ (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure := by
  obtain ⟨Z, hZ, f, hf, hz, _, _, ht, _, hh, _⟩ := hyperinvariant_generator σ hσ
  refine ⟨Z, hZ, f, hf, hz, ht, fun C hC => hh C hC f ?_⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)

end FunctionSpaces

-- Apply the Banach result when the space contains the constant one.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (V : ℂ → E →L[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (Z : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (u : E) (hu : ∀ z : ℂ, ‖z‖ < 1 → V z u = 1) :
    ∃ f : E, V 0 f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧
      u - (2 : ℂ) • Z u ∉ (TI.dominatedMultiples V f).topologicalClosure := by
  obtain ⟨f, hf, hz, _, hout⟩ := BWSRegistry.analytic_noncyclic V ha Z hZ u
    (hu 0 (by simp)) (fun z hz => by rw [hu z hz]; exact one_ne_zero)
  exact ⟨f, hf, hz, hout⟩

-- Specialize division to a kernel at zero and use the same generator.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (V : ℂ → E →ₗ[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (he : ∀ x y : E, (∀ z : ℂ, ‖z‖ < 1 → V z x = V z y) → x = y)
    (Z T : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (hT : ∀ x z, ‖z‖ < 1 → V z x - V 0 x = z * V z (T x))
    (hs : ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ 1) :
    ∃ f : E, V 0 f = 1 ∧ (∀ z : ℂ, ‖z‖ < 1 → V z f ≠ 0) ∧
      let M := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure
      M ≠ ⊤ ∧ ∀ x ∈ M, V 0 x = 0 → ∃ y ∈ M, Z y = x := by
  obtain ⟨f, hf, hz, _, _, hn, _, hdiv⟩ := BWSRegistry.esterle_division V ha he Z T hZ hT hs
  refine ⟨f, hf, hz, hn, fun x hx hx₀ => ?_⟩
  simpa using hdiv 0 (by simp) x hx hx₀

-- Take the hyperinvariant space and specialize its invariance to Z.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (V : ℂ → E →ₗ[ℂ] ℂ)
    (ha : ∀ x : E, ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ (fun w => V w x) z)
    (he : ∀ x y : E, (∀ z : ℂ, ‖z‖ < 1 → V z x = V z y) → x = y)
    (Z T : E →L[ℂ] E) (hZ : ∀ x z, ‖z‖ < 1 → V z (Z x) = z * V z x)
    (hT : ∀ x z, ‖z‖ < 1 → V z x - V 0 x = z * V z (T x))
    (hs : ∀ w ∈ spectrum ℂ T, ‖w‖ ≤ 1) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      (∀ x ∈ M, Z x ∈ M) ∧
      (∀ C : E →L[ℂ] E, C ∘L Z = Z ∘L C → ∀ x ∈ M, C x ∈ M) := by
  obtain ⟨_, _, _, M, _, hc, hb, ht, hh, _⟩ :=
    BWSRegistry.esterle_hyperinvariant V ha he Z T hZ hT hs
  exact ⟨M, hc, hb, ht, hh Z rfl, hh⟩

#check TI.Hardy.EV58
#check TI.Hardy.corollary_of_EV58
#check TI.Hardy.corollary
#print axioms TI.shift_onto_iff_hyperinvariant
#print axioms TI.onto_of_hyperinvariant
#print axioms TI.onto_not_hyperinvariant
#print axioms TI.finite_rank_hyperinvariant
#print axioms TI.hamid_pearcy_operator
#print axioms TI.hamid_pearcy_complex
#print axioms TI.hyperinvariant_of_intertwining
#print axioms TI.Hardy.zeroFree_noncyclic
#print axioms TI.Hardy.single_generator
#print axioms TI.Hardy.corollary
#print axioms TI.Hardy.closest_functional
#print axioms TI.Hardy.dominated_density_iff
#print axioms TI.analytic_boundary_iff
#print axioms TI.analytic_separation
#print axioms BWSRegistry.shields_question_23
#print axioms BWSRegistry.hilbert_weighted_shift_hyperinvariant
#print axioms BWSRegistry.exists_pair_exact
#print axioms BWSRegistry.gbws_hyperinvariant
#print axioms BWSRegistry.finite_multiplicity_hyperinvariant
#print axioms BWSRegistry.lcg_left_action
#print axioms BWSRegistry.real_finite_multiplicity_hyperinvariant
#print axioms BWSRegistry.finite_multiplicity_similarity
#print axioms BWSRegistry.finite_rank_hyperinvariant
#print axioms BWSRegistry.root_subsequence_chain
#print axioms BWSRegistry.root_subsequence_hyperinvariant
#print axioms BWSRegistry.log_subsequence_hyperinvariant
#print axioms BWSRegistry.commuting_positive_hyperinvariant
#print axioms BWSRegistry.hamid_pearcy_problem_4_4
#print axioms BWSRegistry.hamid_pearcy_chain
#print axioms BWSRegistry.zero_free_noncyclic
#print axioms BWSRegistry.analytic_noncyclic
#print axioms BWSRegistry.esterle_division

#print axioms BWSRegistry.esterle_hyperinvariant
#print axioms TI.dominated_hyperinvariant
#print axioms TI.dominated_division
#print axioms TI.Hardy.commutes_iff_mem_polynomial_closure
#print axioms TI.Hardy.hyperinvariant_of_invariant
#print axioms TI.Hardy.hyperinvariant_generator
#print axioms TI.quotient_of_division
#print axioms TI.esterle_two_spaces
#print axioms TI.hamid_pearcy_unitary_chain

-- An actual separable infinite-dimensional example with equal limits,
-- interval spectrum and no eigenvalue at either endpoint.
#check TI.HPExample.fibre
#check TI.HPExample.hypotheses
#check TI.HPExample.constant_example
#print axioms TI.HPExample.fibre
#print axioms TI.HPExample.hypotheses
#print axioms TI.HPExample.constant_example
