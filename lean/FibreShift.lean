module

public import Extensions
public import FibrePair

@[expose] public section

/-!
# A shift criterion from a finite-rank operator on the fibre

We use only the coordinate identity and the action on individual coordinate
vectors. No density assertion about finitely supported sequences is needed.
-/

open scoped ENNReal

noncomputable section

namespace TI.Scalar

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The diagonal algebra of Section 4. Membership means that the conjugates
by the products of weights have uniformly bounded operator norms. -/
def fibreAlgebra (W R : ℤ → V →L[𝕜] V) (hWR : ∀ n, W n * R n = 1)
    (hRW : ∀ n, R n * W n = 1) : Subalgebra 𝕜 (V →L[𝕜] V) :=
  { carrier := {B | ∃ K : ℝ, ∀ j, ‖W j * B * R j‖ ≤ K}
    mul_mem' := by
      rintro B B' ⟨K, hK⟩ ⟨K', hK'⟩
      refine ⟨K * K', fun j => ?_⟩
      have h1 : W j * (B * B') * R j = (W j * B * R j) * (W j * B' * R j) := by
        calc W j * (B * B') * R j = W j * B * 1 * B' * R j := by noncomm_ring
          _ = W j * B * (R j * W j) * B' * R j := by rw [hRW]
          _ = _ := by noncomm_ring
      rw [h1]
      refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul (hK j) (hK' j) (norm_nonneg _) ((norm_nonneg _).trans (hK j))
    add_mem' := by
      rintro B B' ⟨K, hK⟩ ⟨K', hK'⟩
      refine ⟨K + K', fun j => ?_⟩
      rw [mul_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hK j) (hK' j))
    algebraMap_mem' := by
      intro c
      refine ⟨‖algebraMap 𝕜 (V →L[𝕜] V) c‖, fun j => ?_⟩
      rw [← Algebra.commutes, mul_assoc, hWR, mul_one] }

variable {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

/-- Action on a vector supported at a single index. -/
lemma fibre_single (a : ℤ → V →L[𝕜] V)
    (T : lp (fun _ : ℤ => V) p →L[𝕜] lp (fun _ : ℤ => V) p)
    (hT : ∀ (x : lp (fun _ : ℤ => V) p) (n : ℤ), T x (n + 1) = a n (x n)) (j : ℤ) (v : V) :
    T (lp.single p j v) = lp.single p (j + 1) (a j v) := by
  classical
  apply lp.ext
  funext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  rw [hT]
  by_cases h : m = j
  · subst h; rw [lp.single_apply_self, lp.single_apply_self]
  · have h' : m + 1 ≠ j + 1 := by omega
    rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h', map_zero]

/-- The finite-rank criterion of Remark 17 over either scalar field.
The products need only be pointwise invertible and may have unbounded inverses. -/
theorem finite_rank_shift [CompleteSpace V] (a : ℤ → V →L[𝕜] V)
    (T : lp (fun _ : ℤ => V) p →L[𝕜] lp (fun _ : ℤ => V) p)
    (hT : ∀ (x : lp (fun _ : ℤ => V) p) (n : ℤ), T x (n + 1) = a n (x n))
    (W R : ℤ → V →L[𝕜] V) (hWR : ∀ n, W n * R n = 1) (hRW : ∀ n, R n * W n = 1)
    (hWs : ∀ n v, W (n + 1) v = a n (W n v))
    (F : V →L[𝕜] V) (hF : F ≠ 0)
    (hfin : FiniteDimensional 𝕜 (LinearMap.range (F : V →ₗ[𝕜] V)))
    (hb : ∃ K : ℝ, ∀ n, ‖W n * F * R n‖ ≤ K) : HasNHS T := by
  classical
  have hTs := fibre_single a T hT
  have hWRa : ∀ n v, W n (R n v) = v := fun n v => by
    have := congrArg (fun S : V →L[𝕜] V => S v) (hWR n)
    simpa using this
  have hRWa : ∀ n v, R n (W n v) = v := fun n v => by
    have := congrArg (fun S : V →L[𝕜] V => S v) (hRW n)
    simpa using this
  have hRs : ∀ n v, R (n + 1) (a n v) = R n v := by
    intro n v
    have h1 := hWs n (R n v)
    rw [hWRa] at h1
    rw [← h1, hRWa]
  -- the two families attached to a vector and to a functional on the fibre
  let x : V → ℤ → lp (fun _ : ℤ => V) p := fun v n => lp.single p n (W n v)
  let ξ : (V →L[𝕜] 𝕜) → ℤ → (lp (fun _ : ℤ => V) p →L[𝕜] 𝕜) := fun φ n =>
    (φ ∘L R n) ∘L lp.evalCLM 𝕜 (fun _ : ℤ => V) p n
  have hξ : ∀ φ n z, ξ φ n z = φ (R n (z n)) := fun φ n z => rfl
  have hAx : ∀ v n, T (x v n) = x v (n + 1) := by
    intro v n
    simp only [x]
    rw [hTs, hWs]
  have hAξ : ∀ φ n z, ξ φ (n + 1) (T z) = ξ φ n z := by
    intro φ n z
    rw [hξ, hξ, hT, hRs]
  have hbi : ∀ φ v m n, ξ φ m (x v n) = if n = m then φ v else 0 := by
    intro φ v m n
    rw [hξ]
    simp only [x]
    by_cases h : n = m
    · subst h
      rw [lp.single_apply_self, hRWa, ite_eq_left rfl]
    · rw [lp.single_apply_ne _ _ _ (Ne.symm h), map_zero, map_zero, ite_eq_right h]
  have hblk : ∀ (B : lp (fun _ : ℤ => V) p →L[𝕜] lp (fun _ : ℤ => V) p) (i j : ℤ) (v : V),
      ‖(B (lp.single p j v)) i‖ ≤ ‖B‖ * ‖v‖ := by
    intro B i j v
    refine (lp.norm_apply_le_norm p_ne_zero _ i).trans ?_
    refine (B.le_opNorm _).trans ?_
    rw [norm_singleV]
  -- the symbol of the `m`-th diagonal of an operator commuting with `T`
  let D : (lp (fun _ : ℤ => V) p →L[𝕜] lp (fun _ : ℤ => V) p) → ℤ → V →L[𝕜] V := fun B m =>
    R m ∘L lp.evalCLM 𝕜 (fun _ : ℤ => V) p m ∘L B ∘L
      lp.singleContinuousLinearMap 𝕜 (fun _ : ℤ => V) p 0 ∘L W 0
  have hD : ∀ B m v, D B m v = R m (B (lp.single p 0 (W 0 v)) m) := fun _ _ _ => rfl
  have hDt : ∀ B, B ∘L T = T ∘L B → ∀ m j v,
      W (j + m) (D B m (R j v)) = B (lp.single p j v) (j + m) := by
    intro B hB m j v
    have h1 : D B m (R j v) = R (j + m) (B (lp.single p j v) (j + m)) := by
      rw [SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)]
      intro φ
      have h2 := toeplitz T (x (R j v)) (ξ φ) (hAx _) (hAξ φ) B hB m j
      simp only [hξ, x, hWRa] at h2
      exact h2.symm
    rw [h1, hWRa]
  -- the spaces `𝓑_m` of the text
  let 𝓑 : ℤ → Set (V →L[𝕜] V) := fun m => {B | ∃ K : ℝ, ∀ j, ‖W (j + m) * B * R j‖ ≤ K}
  have hDmem : ∀ B, B ∘L T = T ∘L B → ∀ m, D B m ∈ 𝓑 m := by
    intro B hB m
    refine ⟨‖B‖, fun j => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_⟩
    show ‖W (j + m) (D B m (R j v))‖ ≤ _
    rw [hDt B hB m j v]
    exact hblk B _ _ v
  by_cases hA : ∃ m, ∃ v, v ≠ 0 ∧ ∃ φ : V →L[𝕜] 𝕜, φ ≠ 0 ∧ ∀ B ∈ 𝓑 m, φ (B v) = 0
  · -- some `𝓑_m` does not act transitively (Case 1)
    obtain ⟨m, v, hv, φ, hφ, h⟩ := hA
    refine hasNHS_of_pair T (x v 0) ?_ (ξ φ m) ?_ ?_
    · refine single_ne_zeroV 0 _ fun h0 => hv ?_
      rw [← hRWa 0 v, h0, map_zero]
    · intro h0
      apply hφ
      ext v'
      have h1 := hbi φ v' m m
      rw [h0, zero_apply, ite_eq_left rfl] at h1
      rw [← h1, zero_apply]
    · intro B hB
      have h1 := h _ (hDmem B hB m)
      rw [hD] at h1
      exact h1
  · -- Case 2
    push Not at hA
    let S := fibreAlgebra W R hWR hRW
    have hS : ∀ v : V, v ≠ 0 → ∀ φ : V →L[𝕜] 𝕜, φ ≠ 0 → ∃ B ∈ S, φ (B v) ≠ 0 := by
      intro v hv φ hφ
      obtain ⟨B, ⟨L, hL⟩, hne⟩ := hA 0 v hv φ hφ
      exact ⟨B, ⟨L, fun j => by simpa only [add_zero] using hL j⟩, hne⟩
    obtain ⟨v, hv, φ, hφ, K, hK0, hKa⟩ :=
      fibre_pair W R hRWa S (fun _ h => h) hS F hb hF hfin
    have hφ0 : φ ≠ 0 := by
      intro h
      rw [h, zero_apply] at hφ
      exact zero_ne_one hφ
    obtain ⟨B, ⟨K', hK'⟩, hne⟩ := hA (-1) v hv φ hφ0
    have hK'a : ∀ n z, ‖W n (B (R (n + 1) z))‖ ≤ K' * ‖z‖ := by
      intro n z
      have h1 := hK' (n + 1)
      rw [add_neg_cancel_right] at h1
      exact ContinuousLinearMap.le_of_opNorm_le _ h1 z
    have hWpos : ∀ n, 0 < ‖W n v‖ := by
      intro n
      rw [norm_pos_iff]
      intro h0
      apply hv
      rw [← hRWa n v, h0, map_zero]
    have hbpos : 0 < ‖φ (B v)‖ := norm_pos_iff.2 hne
    refine hasNHS_of_shift T (x v) (ξ φ) (hAx v) (hAξ φ)
      (fun m n => by rw [hbi, hφ]) (fun n => ‖W n v‖) hWpos
      (max ‖T‖ (K * K' / ‖φ (B v)‖)) ?_ ?_ (max 1 K) ?_ ?_
    · intro n
      have h1 := hblk T (n + 1) n (W n v)
      rw [hT, lp.single_apply_self, ← hWs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · intro n
      have h1 := hKa n (W n (B (R (n + 1) (W (n + 1) v))))
      have h2 := hK'a n (W (n + 1) v)
      rw [hRWa, hRWa] at h1
      rw [hRWa] at h2
      have h3 : ‖W n v‖ ≤ K * K' / ‖φ (B v)‖ * ‖W (n + 1) v‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hbpos]
        calc ‖W n v‖ * ‖φ (B v)‖ = ‖φ (B v)‖ * ‖W n v‖ := mul_comm _ _
          _ ≤ K * ‖W n (B v)‖ := h1
          _ ≤ K * (K' * ‖W (n + 1) v‖) := mul_le_mul_of_nonneg_left h2 hK0
          _ = _ := by ring
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · intro n
      simp only [x]
      rw [norm_singleV]
      calc ‖W n v‖ = 1 * ‖W n v‖ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · intro n
      have h0 := hWpos n
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      rw [hξ, div_mul_eq_mul_div, le_div_iff₀ h0]
      refine (hKa n (z n)).trans ?_
      exact mul_le_mul (le_max_right _ _) (lp.norm_apply_le_norm p_ne_zero z n) (norm_nonneg _)
        (hK0.trans (le_max_right _ _))

end TI.Scalar
