module

public import TranslationInvariant

@[expose] public section

/-!
# Hyperinvariant subspaces over the real and complex fields

The same diagonal argument proves the orbit criterion (Proposition 11) and
the generalized bilateral shift theorem (Theorem 3) for both fields. The
pair from Remark 10 embeds isometrically in either scalar field.

* `TI.Scalar.hasNHS_of_summable_pair` isolates the argument using two summable series.
* `TI.real_hasNHS_of_orbit` and `TI.real_gbws_hyperinvariant` give the real
  statements of Remark 13. The complex specializations are in `Extensions`.
-/

open Filter Topology

noncomputable section

namespace TI.Scalar

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The real pair of Remark 10, viewed in the scalar field. -/
theorem exists_pair (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ f y : ℤ → 𝕜, f ≠ 0 ∧ y ≠ 0 ∧ Summable (fun n => ‖f n‖ * w n) ∧
      Summable (fun n => ‖y n‖ / w n) ∧ ∀ m : ℤ, HasSum (fun n : ℤ => f n * y (n + m)) 0 := by
  have hC : 0 < C := pos_of_mul_pos_left ((hw _).trans_le (h1 0)) (hw _).le
  have hs (n : ℤ) : |Real.log (w (n + 1)) - Real.log (w n)| ≤ Real.log C := by
    have ha := Real.log_le_log (hw _) (h1 n)
    have hb := Real.log_le_log (hw _) (h2 n)
    rw [Real.log_mul hC.ne' (hw _).ne'] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨f, y, hf0, hy0, hf, hy, h⟩ :=
    TI.exists_real_pair_exact (fun n => Real.log (w n)) (Real.log C) hs
  let K := Real.sqrt 11 * Real.exp (8 * (Real.log C + 2))
  refine ⟨fun n => (f n : 𝕜), fun n => (y n : 𝕜), ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    simpa [hf0] using congrFun h0 0
  · intro h0
    simpa [hy0] using congrFun h0 0
  · refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (hw n).le)
      (fun n => ?_) (TI.summable_bound (K * w 0))
    rw [RCLike.norm_ofReal]
    refine (mul_le_mul_of_nonneg_right (hf n) (hw n).le).trans_eq ?_
    rw [Real.exp_sub, Real.exp_log (hw 0), Real.exp_log (hw n)]
    dsimp only [K]
    have := hw n
    field_simp
  · refine Summable.of_nonneg_of_le (fun n => div_nonneg (norm_nonneg _) (hw n).le)
      (fun n => ?_) (TI.summable_bound (K / w 0))
    rw [RCLike.norm_ofReal]
    refine (div_le_div_of_nonneg_right (hy n) (hw n).le).trans_eq ?_
    rw [Real.exp_sub, Real.exp_log (hw n), Real.exp_log (hw 0)]
    dsimp only [K]
    have := hw n
    field_simp
  · intro m
    simpa only [RCLike.ofRealCLM_apply, RCLike.ofReal_mul, RCLike.ofReal_zero]
      using (RCLike.ofRealCLM (K := 𝕜)).hasSum (h m).2

/-- Double series: if `ξ_{n+m} (x_n) = c_m f_n y_{n+m}` and `∑ₙ f_n y_{n+m} = 0` for all `m`, then
`(∑ ξ_k) (∑ x_n) = 0`. -/
lemma toeplitz_sum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f y : ℤ → 𝕜}
    (hfy : ∀ m : ℤ, HasSum (fun n : ℤ => f n * y (n + m)) 0) (x : ℤ → E) (ξ : ℤ → E →L[𝕜] 𝕜)
    (hx : Summable fun n => ‖x n‖) (hξ : Summable fun k => ‖ξ k‖) (c : ℤ → 𝕜)
    (h : ∀ n m, ξ (n + m) (x n) = c m * (f n * y (n + m)))
    {X : E} (hX : HasSum x X) {Ξ : E →L[𝕜] 𝕜} (hΞ : HasSum ξ Ξ) : Ξ X = 0 := by
  let G : ℤ × ℤ → 𝕜 := fun q => ξ q.1 (x q.2)
  have hG : Summable G := by
    have h4 : Summable (fun q : ℤ × ℤ => ‖ξ q.1‖ * ‖x q.2‖) :=
      hξ.mul_of_nonneg hx (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact Summable.of_norm_bounded h4 fun q => (ξ q.1).le_opNorm _
  have h5 : Ξ X = ∑' q, G q := by
    have h6 := (ContinuousLinearMap.apply 𝕜 𝕜 X).hasSum hΞ
    rw [hG.tsum_prod]
    refine h6.tsum_eq.symm.trans ?_
    exact tsum_congr fun k => ((ξ k).hasSum hX).tsum_eq.symm
  rw [h5]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q => (q.2 + q.1, q.2)
      invFun := fun q => (q.1 - q.2, q.2)
      left_inv := by intro q; ext <;> simp
      right_inv := by intro q; ext <;> simp }
  have he : Summable (fun q => G (e q)) := (e.summable_iff).2 hG
  rw [← e.tsum_eq G, he.tsum_prod]
  have h6 : ∀ k : ℤ, ∑' j, G (e (k, j)) = 0 := by
    intro k
    have h7 : ∀ j, G (e (k, j)) = c k * (f j * y (j + k)) := fun j => h j k
    rw [tsum_congr h7, tsum_mul_left, (hfy k).tsum_eq, mul_zero]
  rw [tsum_congr h6, tsum_zero]

section core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- `A` has a closed subspace, neither `0` nor everything, which is invariant under every bounded
operator commuting with `A`. -/
def HasNHS (A : E →L[𝕜] E) : Prop :=
  ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
    ∀ B : E →L[𝕜] E, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M

lemma comm_apply {A B : E →L[𝕜] E} (h : B ∘L A = A ∘L B) (x : E) : B (A x) = A (B x) := by
  have := congrArg (fun S : E →L[𝕜] E => S x) h
  simpa using this

/-- An annihilating pair `ξ (B x) = 0` for all `B` in the commutant gives a hyperinvariant
subspace. -/
lemma hasNHS_of_pair (A : E →L[𝕜] E) (x : E) (hx : x ≠ 0) (ξ : E →L[𝕜] 𝕜) (hξ : ξ ≠ 0)
    (h : ∀ B : E →L[𝕜] E, B ∘L A = A ∘L B → ξ (B x) = 0) : HasNHS A := by
  let M : Submodule 𝕜 E :=
    ⨅ B : {B : E →L[𝕜] E // B ∘L A = A ∘L B}, LinearMap.ker (ξ.comp B.1 : E →ₗ[𝕜] 𝕜)
  have hM : ∀ z, z ∈ M ↔ ∀ B : E →L[𝕜] E, B ∘L A = A ∘L B → ξ (B z) = 0 := by
    intro z
    simp only [M, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
    rfl
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · have h3 : (M : Set E) =
        ⋂ B : {B : E →L[𝕜] E // B ∘L A = A ∘L B}, (ξ.comp B.1) ⁻¹' {0} := by
      ext z
      simp only [SetLike.mem_coe, hM, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        Subtype.forall]
      rfl
    rw [h3]
    exact isClosed_iInter fun B => isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
  · intro hbot
    have h3 : x ∈ M := (hM x).2 h
    rw [hbot, Submodule.mem_bot] at h3
    exact hx h3
  · intro htop
    apply hξ
    ext z
    have h3 : z ∈ M := by rw [htop]; exact Submodule.mem_top
    exact (hM z).1 h3 (ContinuousLinearMap.id 𝕜 E) (by ext y; rfl)
  · intro B hB z hz
    rw [hM] at hz ⊢
    intro B' hB'
    refine hz (B' ∘L B) ?_
    ext y
    simp only [ContinuousLinearMap.comp_apply]
    rw [comm_apply hB, comm_apply hB']

/-- If `A ≠ 0` is not injective, `ker A` is a nontrivial closed hyperinvariant subspace. -/
lemma hasNHS_ker (A : E →L[𝕜] E) (hA : A ≠ 0) (x : E) (hx : x ≠ 0) (h : A x = 0) : HasNHS A := by
  refine ⟨LinearMap.ker (A : E →ₗ[𝕜] E), A.isClosed_ker, ?_, ?_, ?_⟩
  · intro hbot
    have h1 : x ∈ LinearMap.ker (A : E →ₗ[𝕜] E) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, h]
    rw [hbot, Submodule.mem_bot] at h1
    exact hx h1
  · intro htop
    apply hA
    ext1 z
    have h1 : z ∈ LinearMap.ker (A : E →ₗ[𝕜] E) := by rw [htop]; exact Submodule.mem_top
    simpa using h1
  · intro B hB z hz
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz ⊢
    rw [← comm_apply hB, hz, map_zero]

/-- matrix entries of an operator commuting with a "shift" are constant on diagonals -/
lemma toeplitz (A : E →L[𝕜] E) (x : ℤ → E) (ξ : ℤ → E →L[𝕜] 𝕜)
    (hAx : ∀ n, A (x n) = x (n + 1)) (hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z)
    (B : E →L[𝕜] E) (hB : B ∘L A = A ∘L B) (k j : ℤ) :
    ξ (j + k) (B (x j)) = ξ k (B (x 0)) := by
  refine diag_const (fun n j => ξ n (B (x j))) ?_ k j
  intro n j
  show ξ (n + 1) (B (x (j + 1))) = ξ n (B (x j))
  rw [← hAx, comm_apply hB, hAξ]

/-- Given a vanishing pair of correlations, the two weighted norm sums suffice.
This also applies to pairs with faster decay and polynomially growing norm products. -/
theorem hasNHS_of_summable_pair [CompleteSpace E] (A : E →L[𝕜] E) (x : ℤ → E)
    (ξ : ℤ → E →L[𝕜] 𝕜) (hAx : ∀ n, A (x n) = x (n + 1))
    (hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z)
    (hbi : ∀ m n, ξ m (x n) = if n = m then 1 else 0)
    {f y : ℤ → 𝕜} (hf0 : f ≠ 0) (hy0 : y ≠ 0)
    (hfx : Summable (fun n => ‖f n‖ * ‖x n‖)) (hyξ : Summable (fun n => ‖y n‖ * ‖ξ n‖))
    (h : ∀ m : ℤ, HasSum (fun n : ℤ => f n * y (n + m)) 0) : HasNHS A := by
  classical
  have hX : Summable (fun n => f n • x n) :=
    Summable.of_norm (hfx.congr fun n => (norm_smul _ _).symm)
  have hΞ : Summable (fun n => y n • ξ n) :=
    Summable.of_norm (hyξ.congr fun n => (norm_smul _ _).symm)
  obtain ⟨X, hX⟩ := hX
  obtain ⟨Ξ, hΞ⟩ := hΞ
  -- evaluation of functionals on the series
  have evX : ∀ η : E →L[𝕜] 𝕜, HasSum (fun n => f n * η (x n)) (η X) := by
    intro η
    have := η.hasSum hX
    simpa only [map_smul, smul_eq_mul] using this
  have evΞ : ∀ z : E, HasSum (fun n => y n * ξ n z) (Ξ z) := by
    intro z
    have := (ContinuousLinearMap.apply 𝕜 𝕜 z).hasSum hΞ
    simpa only [map_smul, smul_eq_mul, ContinuousLinearMap.apply_apply] using this
  refine hasNHS_of_pair A X ?_ Ξ ?_ ?_
  · -- `X ≠ 0`
    obtain ⟨n0, hn0⟩ : ∃ n, f n ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf0 (funext hc)
    intro hX0
    have h3 := evX (ξ n0)
    rw [hX0, map_zero] at h3
    have h4 : HasSum (fun n => f n * ξ n0 (x n)) (f n0 * ξ n0 (x n0)) := by
      refine hasSum_single n0 fun n hn => ?_
      rw [hbi, ite_eq_right hn, mul_zero]
    rw [hbi, ite_eq_left rfl, mul_one] at h4
    exact hn0 (h4.unique h3)
  · -- `Ξ ≠ 0`
    obtain ⟨n0, hn0⟩ : ∃ n, y n ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hy0 (funext hc)
    intro hΞ0
    have h3 := evΞ (x n0)
    rw [hΞ0, zero_apply] at h3
    have h4 : HasSum (fun n => y n * ξ n (x n0)) (y n0 * ξ n0 (x n0)) := by
      refine hasSum_single n0 fun n hn => ?_
      rw [hbi, ite_eq_right (Ne.symm hn), mul_zero]
    rw [hbi, ite_eq_left rfl, mul_one] at h4
    exact hn0 (h4.unique h3)
  · -- the double series
    intro B hB
    refine toeplitz_sum_zero h (fun n => f n • x n) (fun k => y k • (ξ k).comp B)
      (hfx.congr fun n => (norm_smul _ _).symm) ?_ (fun m => ξ m (B (x 0))) (fun n m => ?_) hX
      (Ξ := Ξ.comp B) ?_
    · refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) (hyξ.mul_right ‖B‖)
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    · rw [← toeplitz A x ξ hAx hAξ B hB m n]
      simp only [map_smul, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
      ring
    · have := ((ContinuousLinearMap.compL 𝕜 E E 𝕜).flip B).hasSum hΞ
      simpa using this

/-- **Core lemma.** `A x_n = x_{n+1}`, `ξ_{n+1} ∘ A = ξ_n`, `ξ_m x_n = δ_{mn}`,
`‖x_n‖ ≤ K w_n`, `‖ξ_n‖ ≤ K / w_n` with a weight `w` whose consecutive ratios are bounded. -/
theorem hasNHS_of_shift [CompleteSpace E] (A : E →L[𝕜] E) (x : ℤ → E) (ξ : ℤ → E →L[𝕜] 𝕜)
    (hAx : ∀ n, A (x n) = x (n + 1)) (hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z)
    (hbi : ∀ m n, ξ m (x n) = if n = m then 1 else 0)
    (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1))
    (K : ℝ) (hxK : ∀ n, ‖x n‖ ≤ K * w n) (hξK : ∀ n, ‖ξ n‖ ≤ K / w n) : HasNHS A := by
  obtain ⟨f, y, hf0, hy0, hf, hy, h⟩ := exists_pair (𝕜 := 𝕜) w hw C h1 h2
  -- the two absolutely convergent series
  have hfx : Summable (fun n => ‖f n‖ * ‖x n‖) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hf.mul_left K)
    calc ‖f n‖ * ‖x n‖ ≤ ‖f n‖ * (K * w n) := mul_le_mul_of_nonneg_left (hxK n) (norm_nonneg _)
      _ = _ := by ring
  have hyξ : Summable (fun n => ‖y n‖ * ‖ξ n‖) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hy.mul_left K)
    calc ‖y n‖ * ‖ξ n‖ ≤ ‖y n‖ * (K / w n) := mul_le_mul_of_nonneg_left (hξK n) (norm_nonneg _)
      _ = _ := by ring
  exact hasNHS_of_summable_pair A x ξ hAx hAξ hbi hf0 hy0 hfx hyξ h

/-- Proposition 11 with the two suprema in the statement of the paper. -/
theorem hasNHS_of_orbit [CompleteSpace E] (A : E →L[𝕜] E) (x : ℤ → E) (ξ : ℤ → E →L[𝕜] 𝕜)
    (hAx : ∀ n, A (x n) = x (n + 1)) (hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z)
    (hbi : ∀ m n, ξ m (x n) = if n = m then 1 else 0)
    (hratio : BddAbove (Set.range fun n => ‖x n‖ / ‖x (n + 1)‖))
    (hprod : BddAbove (Set.range fun n => ‖x n‖ * ‖ξ n‖)) : HasNHS A := by
  have hx : ∀ n, 0 < ‖x n‖ := by
    intro n
    apply norm_pos_iff.2
    intro hn
    have h := hbi n n
    rw [hn, map_zero, ite_eq_left rfl] at h
    exact zero_ne_one h
  obtain ⟨R, hR⟩ := hratio
  obtain ⟨P, hP⟩ := hprod
  refine hasNHS_of_shift A x ξ hAx hAξ hbi (fun n => ‖x n‖) hx (max ‖A‖ R)
    (fun n => ?_) (fun n => ?_) (max 1 P) (fun n => ?_) (fun n => ?_)
  · rw [← hAx]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx n).le)
  · exact (div_le_iff₀ (hx (n + 1))).1 ((hR ⟨n, rfl⟩).trans (le_max_right _ _))
  · exact le_mul_of_one_le_left (hx n).le (le_max_left _ _)
  · rw [le_div_iff₀ (hx n), mul_comm]
    exact (hP ⟨n, rfl⟩).trans (le_max_right _ _)

end core

/-! ## 2. Theorem 3: generalised bilateral weighted shifts on a Banach space -/

section thm3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The transpose relation `e'_{n+1} ∘ A = α_n e'_n`; this is where density of the span is used. -/
lemma dual_shift (e : ℤ → E) (hspan : (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤)
    (e' : ℤ → E →L[𝕜] 𝕜) (hbi : ∀ m n, e' m (e n) = if n = m then 1 else 0)
    (α : ℤ → 𝕜) (A : E →L[𝕜] E) (hA : ∀ n, A (e n) = α n • e (n + 1)) (n : ℤ) (z : E) :
    e' (n + 1) (A z) = α n * e' n z := by
  have h1 : (e' (n + 1)).comp A = α n • e' n := by
    refine ContinuousLinearMap.ext_on
      ((Submodule.dense_iff_topologicalClosure_eq_top).2 hspan) ?_
    rintro _ ⟨k, rfl⟩
    rw [ContinuousLinearMap.comp_apply, hA, map_smul, smul_eq_mul, smul_apply,
      smul_eq_mul, hbi, hbi]
    by_cases hk : k = n
    · subst hk; simp
    · have hk' : k + 1 ≠ n + 1 := by omega
      rw [ite_eq_right hk, ite_eq_right hk', mul_zero, mul_zero]
  have h2 := congrArg (fun S : E →L[𝕜] 𝕜 => S z) h1
  simpa using h2

/-- **Theorem 3**, for bounded (not necessarily normalised) `e n`. -/
theorem gbws_hyperinvariant_of_bounded [CompleteSpace E]
    (e : ℤ → E) (b : ℝ) (he : ∀ n, ‖e n‖ ≤ b)
    (hspan : (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤)
    (e' : ℤ → E →L[𝕜] 𝕜) (hbi : ∀ m n, e' m (e n) = if n = m then 1 else 0)
    (β : ℝ) (hβ : ∀ n, ‖e' n‖ ≤ β)
    (α : ℤ → 𝕜) (A : E →L[𝕜] E) (hA : ∀ n, A (e n) = α n • e (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : E →L[𝕜] E, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M := by
  classical
  have hb : 0 ≤ b := (norm_nonneg _).trans (he 0)
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0)
  have hne : ∀ n, e n ≠ 0 := by
    intro n h
    have := hbi n n
    rw [h, map_zero, ite_eq_left rfl] at this
    exact zero_ne_one this
  have hαA : ∀ n, ‖α n‖ ≤ β * (‖A‖ * b) := by
    intro n
    have h1 : e' (n + 1) (A (e n)) = α n := by
      rw [hA, map_smul, hbi, ite_eq_left rfl, smul_eq_mul, mul_one]
    rw [← h1]
    calc ‖e' (n + 1) (A (e n))‖ ≤ ‖e' (n + 1)‖ * ‖A (e n)‖ := (e' (n + 1)).le_opNorm _
      _ ≤ β * (‖A‖ * b) := by
          refine mul_le_mul (hβ _) ?_ (norm_nonneg _) hβ0
          exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he n) (norm_nonneg _))
  by_cases hz : ∃ n, α n = 0
  · -- (0) a zero weight
    obtain ⟨n, hn⟩ := hz
    exact hasNHS_ker A hA0 (e n) (hne n) (by rw [hA, hn, zero_smul])
  push Not at hz
  obtain ⟨u, hu0, hu⟩ := exists_u α hz
  have hupos : ∀ n, 0 < ‖u n‖ := fun n => norm_pos_iff.2 (hu0 n)
  -- the normalised sequences
  let x : ℤ → E := fun n => u n • e n
  let ξ : ℤ → E →L[𝕜] 𝕜 := fun n => (u n)⁻¹ • e' n
  have hAx : ∀ n, A (x n) = x (n + 1) := by
    intro n
    simp only [x]
    rw [map_smul, hA, hu, smul_smul, mul_comm]
  have hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z := by
    intro n z
    simp only [ξ, smul_apply, smul_eq_mul]
    rw [dual_shift e hspan e' hbi α A hA, hu]
    have h1 := hz n
    have h2 := hu0 n
    field_simp
  have hxi : ∀ m n, ξ m (x n) = if n = m then 1 else 0 := by
    intro m n
    simp only [ξ, x, smul_apply, smul_eq_mul, map_smul, hbi]
    by_cases h : n = m
    · subst h
      rw [ite_eq_left rfl, mul_one, mul_inv_cancel₀ (hu0 n)]
    · rw [ite_eq_right h, mul_zero, mul_zero]
  have hxn : ∀ n, ‖x n‖ ≤ b * ‖u n‖ := by
    intro n
    simp only [x]
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (he n) (norm_nonneg _)
  have hξn : ∀ n, ‖ξ n‖ ≤ β / ‖u n‖ := by
    intro n
    simp only [ξ]
    rw [norm_smul, norm_inv, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hβ n) (inv_nonneg.2 (norm_nonneg _))
  by_cases hinf : ∀ ε : ℝ, 0 < ε → ∃ n, ‖α n‖ < ε
  · -- (1) weights not bounded below
    refine hasNHS_of_pair A (x 0) (smul_ne_zero (hu0 0) (hne 0)) (ξ (-1)) ?_ ?_
    · intro h
      have h1 := hxi (-1) (-1)
      rw [h, zero_apply, ite_eq_left rfl] at h1
      exact zero_ne_one h1
    · intro B hB
      obtain ⟨c, hc⟩ : ∃ c, c = ξ (-1) (B (x 0)) := ⟨_, rfl⟩
      rw [← hc]
      have hcb : ∀ i : ℤ, ‖c‖ ≤ β * ‖B‖ * b * ‖α i‖ := by
        intro i
        have h1 := toeplitz A x ξ hAx hAξ B hB (-1) (i + 1)
        rw [← hc, add_neg_cancel_right] at h1
        have h3 := hupos i
        rw [← h1]
        calc ‖ξ i (B (x (i + 1)))‖ ≤ ‖ξ i‖ * (‖B‖ * ‖x (i + 1)‖) :=
              ((ξ i).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
          _ ≤ (β / ‖u i‖) * (‖B‖ * (b * ‖u (i + 1)‖)) := by
              refine mul_le_mul (hξn i) ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left (hxn _) (norm_nonneg _)
          _ = _ := by
              rw [hu, norm_mul]
              field_simp
      by_contra hne'
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hne'
      have hD : 0 ≤ β * ‖B‖ * b := by positivity
      have hD1 : 0 < β * ‖B‖ * b + 1 := by linarith
      obtain ⟨i, hi⟩ := hinf (‖c‖ / (β * ‖B‖ * b + 1)) (by positivity)
      have h1 := hcb i
      rw [lt_div_iff₀ hD1] at hi
      have h2 : 0 ≤ ‖α i‖ := norm_nonneg _
      nlinarith
  · -- (2) weights bounded below
    push Not at hinf
    obtain ⟨ε, hε, hα⟩ := hinf
    refine hasNHS_of_shift A x ξ hAx hAξ hxi (fun n => ‖u n‖) hupos (max (β * (‖A‖ * b)) ε⁻¹)
      ?_ ?_ (max b β) ?_ ?_
    · intro n
      simp only [hu, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hαA n).trans (le_max_left _ _)) (norm_nonneg _)
    · intro n
      simp only [hu, norm_mul]
      have h1 : 1 ≤ max (β * (‖A‖ * b)) ε⁻¹ * ‖α n‖ := by
        calc (1 : ℝ) = ε⁻¹ * ε := by field_simp
          _ ≤ _ := mul_le_mul (le_max_right _ _) (hα n) hε.le
              ((inv_pos.2 hε).le.trans (le_max_right _ _))
      calc ‖u n‖ = 1 * ‖u n‖ := by ring
        _ ≤ (max (β * (‖A‖ * b)) ε⁻¹ * ‖α n‖) * ‖u n‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := by ring
    · intro n
      exact (hxn n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · intro n
      refine (hξn n).trans ?_
      have := hupos n
      gcongr
      exact le_max_right _ _

/-- **Theorem 3** (generalised bilateral weighted shifts), over either field: `E` a
Banach space, `e n` of norm one with dense linear span and a bounded biorthogonal sequence `e' n`,
`A ≠ 0` bounded with `A (e n) = α n • e (n+1)`. -/
theorem gbws_hyperinvariant [CompleteSpace E]
    (e : ℤ → E) (he : ∀ n, ‖e n‖ = 1)
    (hspan : (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤)
    (e' : ℤ → E →L[𝕜] 𝕜) (hbi : ∀ m n, e' m (e n) = if n = m then 1 else 0)
    (β : ℝ) (hβ : ∀ n, ‖e' n‖ ≤ β)
    (α : ℤ → 𝕜) (A : E →L[𝕜] E) (hA : ∀ n, A (e n) = α n • e (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : E →L[𝕜] E, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M :=
  gbws_hyperinvariant_of_bounded e 1 (fun n => (he n).le) hspan e' hbi β hβ α A hA hA0

end thm3

end TI.Scalar

namespace TI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Proposition 11 on a real Banach space, as in Remark 13. -/
theorem real_hasNHS_of_orbit [CompleteSpace E] (A : E →L[ℝ] E) (x : ℤ → E) (ξ : ℤ → E →L[ℝ] ℝ)
    (hAx : ∀ n, A (x n) = x (n + 1)) (hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z)
    (hbi : ∀ m n, ξ m (x n) = if n = m then 1 else 0)
    (hratio : BddAbove (Set.range fun n => ‖x n‖ / ‖x (n + 1)‖))
    (hprod : BddAbove (Set.range fun n => ‖x n‖ * ‖ξ n‖)) :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : E →L[ℝ] E, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M :=
  Scalar.hasNHS_of_orbit A x ξ hAx hAξ hbi hratio hprod

/-- Theorem 3 on a real Banach space, as in Remark 13. Individual weights may vanish. -/
theorem real_gbws_hyperinvariant [CompleteSpace E]
    (e : ℤ → E) (he : ∀ n, ‖e n‖ = 1)
    (hspan : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤)
    (e' : ℤ → E →L[ℝ] ℝ) (hbi : ∀ m n, e' m (e n) = if n = m then 1 else 0)
    (β : ℝ) (hβ : ∀ n, ‖e' n‖ ≤ β)
    (α : ℤ → ℝ) (A : E →L[ℝ] E) (hA : ∀ n, A (e n) = α n • e (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : E →L[ℝ] E, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M :=
  Scalar.gbws_hyperinvariant e he hspan e' hbi β hβ α A hA hA0

end TI

end
