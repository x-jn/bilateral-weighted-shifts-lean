module

public import TranslationInvariant
public import RealScalars

@[expose] public section

/-!
# Extensions of `TranslationInvariant.lean`

Corollary 2, Theorems 3–5, Proposition 11 and Remark 16 of `paper/main.tex`.
Sections 1 and 2 specialize the scalar-field proofs from `RealScalars` to the complex field.

* `TI.lp_translation_action` and `TI.c0_translation_action` give bounded representations of
  the integers in weighted coordinates and subspaces mapped onto themselves by every translation.
  Their real counterparts are `TI.real_lp_translation_action` and `TI.real_c0_translation_action`.
* `TI.hasNHS_of_orbit` gives the criterion for two-sided orbits with the bounds in
  Proposition 11. Its auxiliary-weight formulation is `TI.hasNHS_of_shift`.
* `TI.gbws_hyperinvariant` treats generalized bilateral weighted shifts on a complex Banach
  space. See also `TI.gbws_hyperinvariant_of_bounded` and `TI.hilbert_weighted_shift_hyperinvariant`.
* `TI.finite_multiplicity_hyperinvariant` treats every finite-dimensional normed fibre and
  `1 ≤ p ≤ ∞`. For matrix weights, see `TI.matrix_coordinate_hyperinvariant` on this full
  range and `TI.matrix_weighted_shift_hyperinvariant` on elementary vectors for finite `p`.
* `TI.lcg_left_action` gives the common invariant subspace of the left regular representation
  on the weighted space for `1 ≤ p < ∞`. See also `TI.lcg_left_translations`,
  `TI.lcg_left_invariant_subspace`, `TI.lcg_left_invariant_subspace_add` and `TI.real_line`.
  See also the real version in `TI.real_lcg_left_action`.
  For discrete groups the results `TI.discrete_group_left_invariant_subspace` and
  `TI.discrete_group_left_translations` include `p = ∞`.
* `TI.invertible_weighted_shift_not_unicellular` gives two incomparable invariant subspaces.
-/

open scoped BigOperators ENNReal
open Filter Topology

noncomputable section

namespace TI

/-! ## 1. Two general criteria for hyperinvariant subspaces -/

/-- Double series: if `ξ_{n+m} (x_n) = c_m f_n y_{n+m}` and `∑ₙ f_n y_{n+m} = 0` for all `m`, then
`(∑ ξ_k) (∑ x_n) = 0`. -/
lemma toeplitz_sum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f y : ℤ → ℂ}
    (hfy : ∀ m : ℤ, HasSum (fun n : ℤ => f n * y (n + m)) 0) (x : ℤ → E) (ξ : ℤ → E →L[ℂ] ℂ)
    (hx : Summable fun n => ‖x n‖) (hξ : Summable fun k => ‖ξ k‖) (c : ℤ → ℂ)
    (h : ∀ n m, ξ (n + m) (x n) = c m * (f n * y (n + m)))
    {X : E} (hX : HasSum x X) {Ξ : E →L[ℂ] ℂ} (hΞ : HasSum ξ Ξ) : Ξ X = 0 :=
  Scalar.toeplitz_sum_zero hfy x ξ hx hξ c h hX hΞ

section core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `A` has a closed subspace, neither `0` nor everything, which is invariant under every bounded
operator commuting with `A`. -/
def HasNHS (A : E →L[ℂ] E) : Prop := Scalar.HasNHS A

lemma comm_apply {A B : E →L[ℂ] E} (h : B ∘L A = A ∘L B) (x : E) : B (A x) = A (B x) :=
  Scalar.comm_apply h x

/-- An annihilating pair `ξ (B x) = 0` for all `B` in the commutant gives a hyperinvariant
subspace. -/
lemma hasNHS_of_pair (A : E →L[ℂ] E) (x : E) (hx : x ≠ 0) (ξ : E →L[ℂ] ℂ) (hξ : ξ ≠ 0)
    (h : ∀ B : E →L[ℂ] E, B ∘L A = A ∘L B → ξ (B x) = 0) : HasNHS A :=
  Scalar.hasNHS_of_pair A x hx ξ hξ h

/-- If `A ≠ 0` is not injective, `ker A` is a nontrivial closed hyperinvariant subspace. -/
lemma hasNHS_ker (A : E →L[ℂ] E) (hA : A ≠ 0) (x : E) (hx : x ≠ 0) (h : A x = 0) : HasNHS A :=
  Scalar.hasNHS_ker A hA x hx h

/-- matrix entries of an operator commuting with a "shift" are constant on diagonals -/
lemma toeplitz (A : E →L[ℂ] E) (x : ℤ → E) (ξ : ℤ → E →L[ℂ] ℂ)
    (hAx : ∀ n, A (x n) = x (n + 1)) (hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z)
    (B : E →L[ℂ] E) (hB : B ∘L A = A ∘L B) (k j : ℤ) :
    ξ (j + k) (B (x j)) = ξ k (B (x 0)) :=
  Scalar.toeplitz A x ξ hAx hAξ B hB k j

/-- **Core lemma.** `A x_n = x_{n+1}`, `ξ_{n+1} ∘ A = ξ_n`, `ξ_m x_n = δ_{mn}`,
`‖x_n‖ ≤ K w_n`, `‖ξ_n‖ ≤ K / w_n` with a weight `w` whose consecutive ratios are bounded. -/
theorem hasNHS_of_shift [CompleteSpace E] (A : E →L[ℂ] E) (x : ℤ → E) (ξ : ℤ → E →L[ℂ] ℂ)
    (hAx : ∀ n, A (x n) = x (n + 1)) (hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z)
    (hbi : ∀ m n, ξ m (x n) = if n = m then 1 else 0)
    (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1))
    (K : ℝ) (hxK : ∀ n, ‖x n‖ ≤ K * w n) (hξK : ∀ n, ‖ξ n‖ ≤ K / w n) : HasNHS A :=
  Scalar.hasNHS_of_shift A x ξ hAx hAξ hbi w hw C h1 h2 K hxK hξK

/-- Proposition 11 with the two suprema in the statement of the paper. -/
theorem hasNHS_of_orbit [CompleteSpace E] (A : E →L[ℂ] E) (x : ℤ → E) (ξ : ℤ → E →L[ℂ] ℂ)
    (hAx : ∀ n, A (x n) = x (n + 1)) (hAξ : ∀ n z, ξ (n + 1) (A z) = ξ n z)
    (hbi : ∀ m n, ξ m (x n) = if n = m then 1 else 0)
    (hratio : BddAbove (Set.range fun n => ‖x n‖ / ‖x (n + 1)‖))
    (hprod : BddAbove (Set.range fun n => ‖x n‖ * ‖ξ n‖)) : HasNHS A :=
  Scalar.hasNHS_of_orbit A x ξ hAx hAξ hbi hratio hprod

end core

/-! ## 2. Theorem 3: generalised bilateral weighted shifts on a Banach space -/

section thm3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The transpose relation `e'_{n+1} ∘ A = α_n e'_n`; this is where density of the span is used. -/
lemma dual_shift (e : ℤ → E) (hspan : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (e' : ℤ → E →L[ℂ] ℂ) (hbi : ∀ m n, e' m (e n) = if n = m then 1 else 0)
    (α : ℤ → ℂ) (A : E →L[ℂ] E) (hA : ∀ n, A (e n) = α n • e (n + 1)) (n : ℤ) (z : E) :
    e' (n + 1) (A z) = α n * e' n z :=
  Scalar.dual_shift e hspan e' hbi α A hA n z

/-- **Theorem 3**, for bounded (not necessarily normalised) `e n`. -/
theorem gbws_hyperinvariant_of_bounded [CompleteSpace E]
    (e : ℤ → E) (b : ℝ) (he : ∀ n, ‖e n‖ ≤ b)
    (hspan : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (e' : ℤ → E →L[ℂ] ℂ) (hbi : ∀ m n, e' m (e n) = if n = m then 1 else 0)
    (β : ℝ) (hβ : ∀ n, ‖e' n‖ ≤ β)
    (α : ℤ → ℂ) (A : E →L[ℂ] E) (hA : ∀ n, A (e n) = α n • e (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : E →L[ℂ] E, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M :=
  Scalar.gbws_hyperinvariant_of_bounded e b he hspan e' hbi β hβ α A hA hA0

/-- **Theorem 3** (generalised bilateral weighted shifts), exactly as in the text: `E` a complex
Banach space, `e n` of norm one with dense linear span and a bounded biorthogonal sequence `e' n`,
`A ≠ 0` bounded with `A (e n) = α n • e (n+1)`. -/
theorem gbws_hyperinvariant [CompleteSpace E]
    (e : ℤ → E) (he : ∀ n, ‖e n‖ = 1)
    (hspan : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (e' : ℤ → E →L[ℂ] ℂ) (hbi : ∀ m n, e' m (e n) = if n = m then 1 else 0)
    (β : ℝ) (hβ : ∀ n, ‖e' n‖ ≤ β)
    (α : ℤ → ℂ) (A : E →L[ℂ] E) (hA : ∀ n, A (e n) = α n • e (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : E →L[ℂ] E, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M :=
  Scalar.gbws_hyperinvariant e he hspan e' hbi β hβ α A hA hA0

end thm3

/-! ## 3. Theorem 4: finite multiplicity (coordinate form, any finite-dimensional fibre) -/

section burnside
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Burnside's theorem (from Mathlib), in the form used below: a unital algebra of operators on a
finite-dimensional complex space for which no nonzero `v`, `φ` satisfy `φ (B v) = 0` for all `B`
contains every operator. -/
lemma burnside_mem [Nontrivial V] (S : Subalgebra ℂ (V →L[ℂ] V))
    (h : ∀ v : V, v ≠ 0 → ∀ φ : V →L[ℂ] ℂ, φ ≠ 0 → ∃ B ∈ S, φ (B v) ≠ 0) (P : V →L[ℂ] V) :
    P ∈ S := by
  have htower : IsScalarTower ℂ S V := ⟨fun c s v => rfl⟩
  have hsimple : IsSimpleModule S V := by
    rw [isSimpleModule_iff]
    refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun N => ?_ }
    by_contra hcon
    push Not at hcon
    obtain ⟨hN0, hN1⟩ := hcon
    obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
    have hlt : N.restrictScalars ℂ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hN1
      rw [eq_top_iff]
      intro z _
      have : z ∈ N.restrictScalars ℂ := by rw [htop]; exact Submodule.mem_top
      exact this
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    obtain ⟨B, hB, hne⟩ := h v hv0 (LinearMap.toContinuousLinearMap φ) (by
      intro h0
      apply hφ0
      ext z
      have := congrArg (fun S : V →L[ℂ] ℂ => S z) h0
      simpa using this)
    apply hne
    have h1 : B v ∈ N.restrictScalars ℂ := N.smul_mem (⟨B, hB⟩ : S) hvN
    exact hφ h1
  obtain ⟨a, ha⟩ := IsSimpleModule.lsmul_surjective_of_isAlgClosed (A := S) (V := V) ℂ
    (P : V →ₗ[ℂ] V)
  have h2 : (a : V →L[ℂ] V) = P := by
    ext z
    exact congrArg (fun f : V →ₗ[ℂ] V => f z) ha
  rw [← h2]
  exact a.2

end burnside

/-- a solution of `U (n+1) = a n * U n` in a group -/
lemma exists_units {Γ : Type*} [Group Γ] (a : ℤ → Γ) :
    ∃ U : ℤ → Γ, U 0 = 1 ∧ ∀ n, U (n + 1) = a n * U n := by
  let P : ℕ → Γ := fun k => Nat.rec 1 (fun k r => a (k : ℤ) * r) k
  let Q : ℕ → Γ := fun k => Nat.rec 1 (fun k r => (a (-((k : ℤ) + 1)))⁻¹ * r) k
  have hP0 : P 0 = 1 := rfl
  have hQ0 : Q 0 = 1 := rfl
  have hP : ∀ k : ℕ, P (k + 1) = a (k : ℤ) * P k := fun k => rfl
  have hQ : ∀ k : ℕ, Q (k + 1) = (a (-((k : ℤ) + 1)))⁻¹ * Q k := fun k => rfl
  refine ⟨fun n => if 0 ≤ n then P n.toNat else Q (-n).toNat, ?_, ?_⟩
  · simp [hP0]
  · intro n
    rcases le_or_gt 0 n with h | h
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have e1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have h0 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
      simp only [h, h0, ite_true, e1, Int.toNat_natCast, hP]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      have h1 : ¬ (0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
      have e2 : (- -((k : ℤ) + 1)).toNat = k + 1 := by omega
      have e3 : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
      rw [e3]
      simp only [h1, ite_false, e2, hQ, mul_inv_cancel_left]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp [hP0, hQ0]
      · have h2 : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
        have e4 : (- -(k : ℤ)).toNat = k := by omega
        simp only [h2, ite_false, e4]

section thm4
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

lemma T_singleV (a : ℤ → V →L[ℂ] V)
    (T : lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p)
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

omit [NormedSpace ℂ V] in
lemma norm_singleV (j : ℤ) (v : V) : ‖(lp.single p j v : lp (fun _ : ℤ => V) p)‖ = ‖v‖ :=
  lp.norm_single (E := fun _ : ℤ => V) (lt_of_lt_of_le zero_lt_one hp1.out) j v

omit [NormedSpace ℂ V] in
lemma single_ne_zeroV (j : ℤ) (v : V) (hv : v ≠ 0) :
    (lp.single p j v : lp (fun _ : ℤ => V) p) ≠ 0 := by
  intro h
  have h1 := norm_singleV (p := p) j v
  rw [h, norm_zero] at h1
  exact hv (norm_eq_zero.1 h1.symm)

/-- **Theorem 4** (finite multiplicity), coordinate form, for an arbitrary finite-dimensional
normed space `V` as fibre and `1 ≤ p ≤ ∞`. -/
theorem finite_multiplicity_hyperinvariant [FiniteDimensional ℂ V] (a : ℤ → V →L[ℂ] V)
    (T : lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p)
    (hT : ∀ (x : lp (fun _ : ℤ => V) p) (n : ℤ), T x (n + 1) = a n (x n)) (hT0 : T ≠ 0) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => V) p),
      IsClosed (M : Set (lp (fun _ : ℤ => V) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  classical
  have hTs := T_singleV a T hT
  have hV : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    apply hT0
    ext x n
    exact Subsingleton.elim _ _
  by_cases hz : ∃ n, ∃ v, v ≠ 0 ∧ a n v = 0
  · -- a singular weight: the kernel of `T`
    obtain ⟨n, v, hv, hav⟩ := hz
    refine hasNHS_ker T hT0 (lp.single p n v) (single_ne_zeroV n v hv) ?_
    rw [hTs, hav, lp.single_zero]
  push Not at hz
  have hunit : ∀ n, IsUnit (a n) := by
    intro n
    have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (a n : V →ₗ[ℂ] V) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hne
      exact hz n v hne hv
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  choose a' ha' using hunit
  obtain ⟨U, hU0, hU⟩ := exists_units a'
  let W : ℤ → V →L[ℂ] V := fun n => (U n : V →L[ℂ] V)
  let W' : ℤ → V →L[ℂ] V := fun n => ((U n)⁻¹ : (V →L[ℂ] V)ˣ)
  have hWW' : ∀ n, W n * W' n = 1 := fun n => Units.mul_inv _
  have hW'W : ∀ n, W' n * W n = 1 := fun n => Units.inv_mul _
  have hWW'a : ∀ n v, W n (W' n v) = v := fun n v => by
    have := congrArg (fun S : V →L[ℂ] V => S v) (hWW' n)
    simpa using this
  have hW'Wa : ∀ n v, W' n (W n v) = v := fun n v => by
    have := congrArg (fun S : V →L[ℂ] V => S v) (hW'W n)
    simpa using this
  have hWs : ∀ n v, W (n + 1) v = a n (W n v) := by
    intro n v
    have h1 : W (n + 1) = a n * W n := by
      simp only [W]
      rw [hU, Units.val_mul, ha']
    rw [h1]; rfl
  have hW's : ∀ n v, W' (n + 1) (a n v) = W' n v := by
    intro n v
    have h1 := hWs n (W' n v)
    rw [hWW'a] at h1
    rw [← h1, hW'Wa]
  -- the two families attached to a vector and to a functional on the fibre
  let x : V → ℤ → lp (fun _ : ℤ => V) p := fun v n => lp.single p n (W n v)
  let ξ : (V →L[ℂ] ℂ) → ℤ → (lp (fun _ : ℤ => V) p →L[ℂ] ℂ) := fun φ n =>
    (φ ∘L W' n) ∘L lp.evalCLM ℂ (fun _ : ℤ => V) p n
  have hξ : ∀ φ n z, ξ φ n z = φ (W' n (z n)) := fun φ n z => rfl
  have hAx : ∀ v n, T (x v n) = x v (n + 1) := by
    intro v n
    simp only [x]
    rw [hTs, hWs]
  have hAξ : ∀ φ n z, ξ φ (n + 1) (T z) = ξ φ n z := by
    intro φ n z
    rw [hξ, hξ, hT, hW's]
  have hbi : ∀ φ v m n, ξ φ m (x v n) = if n = m then φ v else 0 := by
    intro φ v m n
    rw [hξ]
    simp only [x]
    by_cases h : n = m
    · subst h
      rw [lp.single_apply_self, hW'Wa, ite_eq_left rfl]
    · rw [lp.single_apply_ne _ _ _ (Ne.symm h), map_zero, map_zero, ite_eq_right h]
  have hblk : ∀ (B : lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p) (i j : ℤ) (v : V),
      ‖(B (lp.single p j v)) i‖ ≤ ‖B‖ * ‖v‖ := by
    intro B i j v
    refine (lp.norm_apply_le_norm p_ne_zero _ i).trans ?_
    refine (B.le_opNorm _).trans ?_
    rw [norm_singleV]
  -- the symbol of the `m`-th diagonal of an operator commuting with `T`
  let D : (lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p) → ℤ → V →L[ℂ] V := fun B m =>
    W' m ∘L lp.evalCLM ℂ (fun _ : ℤ => V) p m ∘L B ∘L
      lp.singleContinuousLinearMap ℂ (fun _ : ℤ => V) p 0 ∘L W 0
  have hD : ∀ B m v, D B m v = W' m (B (lp.single p 0 (W 0 v)) m) := fun _ _ _ => rfl
  have hDt : ∀ B, B ∘L T = T ∘L B → ∀ m j v,
      W (j + m) (D B m (W' j v)) = B (lp.single p j v) (j + m) := by
    intro B hB m j v
    have h1 : D B m (W' j v) = W' (j + m) (B (lp.single p j v) (j + m)) := by
      rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)]
      intro φ
      have h2 := toeplitz T (x (W' j v)) (ξ φ) (hAx _) (hAξ φ) B hB m j
      simp only [hξ, x, hWW'a] at h2
      exact h2.symm
    rw [h1, hWW'a]
  -- the spaces `𝓑_m` of the text
  let 𝓑 : ℤ → Set (V →L[ℂ] V) := fun m => {B | ∃ K : ℝ, ∀ j, ‖W (j + m) * B * W' j‖ ≤ K}
  have hDmem : ∀ B, B ∘L T = T ∘L B → ∀ m, D B m ∈ 𝓑 m := by
    intro B hB m
    refine ⟨‖B‖, fun j => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_⟩
    show ‖W (j + m) (D B m (W' j v))‖ ≤ _
    rw [hDt B hB m j v]
    exact hblk B _ _ v
  by_cases hA : ∃ m, ∃ v, v ≠ 0 ∧ ∃ φ : V →L[ℂ] ℂ, φ ≠ 0 ∧ ∀ B ∈ 𝓑 m, φ (B v) = 0
  · -- some `𝓑_m` does not act transitively (Case 1)
    obtain ⟨m, v, hv, φ, hφ, h⟩ := hA
    refine hasNHS_of_pair T (x v 0) ?_ (ξ φ m) ?_ ?_
    · refine single_ne_zeroV 0 _ fun h0 => hv ?_
      rw [← hW'Wa 0 v, h0, map_zero]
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
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℂ) hv
    have hφ0 : φ ≠ 0 := by
      intro h; rw [h, zero_apply] at hφ; exact zero_ne_one hφ
    -- `𝓑_0` is a unital algebra, hence everything
    let S : Subalgebra ℂ (V →L[ℂ] V) :=
      { carrier := {B | ∃ K : ℝ, ∀ j, ‖W j * B * W' j‖ ≤ K}
        mul_mem' := by
          rintro B B' ⟨K, hK⟩ ⟨K', hK'⟩
          refine ⟨K * K', fun j => ?_⟩
          have h1 : W j * (B * B') * W' j = (W j * B * W' j) * (W j * B' * W' j) := by
            calc W j * (B * B') * W' j = W j * B * 1 * B' * W' j := by noncomm_ring
              _ = W j * B * (W' j * W j) * B' * W' j := by rw [hW'W]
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
          refine ⟨‖algebraMap ℂ (V →L[ℂ] V) c‖, fun j => ?_⟩
          rw [← Algebra.commutes, mul_assoc, hWW', mul_one] }
    have hS : ∀ P : V →L[ℂ] V, P ∈ S := by
      refine burnside_mem S fun v hv φ hφ => ?_
      obtain ⟨B, hB, hne⟩ := hA 0 v hv φ hφ
      refine ⟨B, ?_, hne⟩
      obtain ⟨K, hK⟩ := hB
      exact ⟨K, fun j => by have := hK j; rwa [add_zero] at this⟩
    obtain ⟨K, hK⟩ := hS (φ.smulRight v)
    have hKa : ∀ j z, ‖φ (W' j z)‖ * ‖W j v‖ ≤ K * ‖z‖ := by
      intro j z
      have h1 : (W j * φ.smulRight v * W' j) z = φ (W' j z) • W j v := by
        show W j (φ (W' j z) • v) = _
        rw [map_smul]
      rw [← norm_smul, ← h1]
      exact ContinuousLinearMap.le_of_opNorm_le _ (hK j) z
    obtain ⟨B, ⟨K', hK'⟩, hne⟩ := hA (-1) v hv φ hφ0
    have hK'a : ∀ n z, ‖W n (B (W' (n + 1) z))‖ ≤ K' * ‖z‖ := by
      intro n z
      have h1 := hK' (n + 1)
      rw [add_neg_cancel_right] at h1
      exact ContinuousLinearMap.le_of_opNorm_le _ h1 z
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have hWpos : ∀ n, 0 < ‖W n v‖ := by
      intro n
      rw [norm_pos_iff]
      intro h0
      apply hv
      rw [← hW'Wa n v, h0, map_zero]
    have hbpos : 0 < ‖φ (B v)‖ := norm_pos_iff.2 hne
    refine hasNHS_of_shift T (x v) (ξ φ) (hAx v) (hAξ φ)
      (fun m n => by rw [hbi, hφ]) (fun n => ‖W n v‖) hWpos
      (max ‖T‖ (K * K' / ‖φ (B v)‖)) ?_ ?_ (max 1 K) ?_ ?_
    · intro n
      have h1 := hblk T (n + 1) n (W n v)
      rw [hT, lp.single_apply_self, ← hWs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · intro n
      have h1 := hKa n (W n (B (W' (n + 1) (W (n + 1) v))))
      have h2 := hK'a n (W (n + 1) v)
      rw [hW'Wa, hW'Wa] at h1
      rw [hW'Wa] at h2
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

end thm4

/-! ## 4. Theorem 4 with matrix weights (`k × k` matrix weights on `ℓ^p(ℤ, ℂ^k)`) -/

section thm4text
variable {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

/-- For `p < ∞`, an operator given on the elementary vectors `e_n ⊗ v` is given coordinatewise. -/
lemma coord_of_single {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (hp : p ≠ ⊤)
    (a : ℤ → V →L[ℂ] V) (T : lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p)
    (hT : ∀ (n : ℤ) (v : V), T (lp.single p n v) = lp.single p (n + 1) (a n v))
    (x : lp (fun _ : ℤ => V) p) (n : ℤ) : T x (n + 1) = a n (x n) := by
  classical
  have h1 := lp.hasSum_single hp x
  have h2 := ((lp.evalCLM ℂ (fun _ : ℤ => V) p (n + 1)).comp T).hasSum h1
  have h3 : HasSum (fun j => ((lp.evalCLM ℂ (fun _ : ℤ => V) p (n + 1)).comp T)
      (lp.single p j (x j))) (a n (x n)) := by
    have h4 : ∀ j, ((lp.evalCLM ℂ (fun _ : ℤ => V) p (n + 1)).comp T) (lp.single p j (x j)) =
        (lp.single p (j + 1) (a j (x j)) : lp (fun _ : ℤ => V) p) (n + 1) := by
      intro j
      rw [ContinuousLinearMap.comp_apply, hT]
      rfl
    simp only [h4]
    have h5 : a n (x n) = (lp.single p (n + 1) (a n (x n)) : lp (fun _ : ℤ => V) p) (n + 1) := by
      rw [lp.single_apply_self]
    rw [h5]
    refine hasSum_single n fun j hj => ?_
    have hj' : n + 1 ≠ j + 1 := by omega
    rw [lp.single_apply_ne _ _ _ hj']
  exact h2.unique h3

/-- **Theorem 4**, elementary-vector variant: `1 ≤ p < ∞`, `T` bounded and nonzero on `ℓ^p(ℤ, ℂ^k)`
with `T (e_n ⊗ ξ) = e_{n+1} ⊗ A_n ξ`, `A_n` arbitrary `k × k` matrices.
(`lp.single p n ξ` is `e_n ⊗ ξ`; `ℂ^k` carries the Euclidean norm.) -/
theorem matrix_weighted_shift_hyperinvariant (k : ℕ) (hp : p ≠ ⊤)
    (A : ℤ → Matrix (Fin k) (Fin k) ℂ)
    (T : lp (fun _ : ℤ => EuclideanSpace ℂ (Fin k)) p →L[ℂ]
      lp (fun _ : ℤ => EuclideanSpace ℂ (Fin k)) p)
    (hT : ∀ (n : ℤ) (ξ : EuclideanSpace ℂ (Fin k)),
      T (lp.single p n ξ) = lp.single p (n + 1) (WithLp.toLp 2 ((A n).mulVec ξ.ofLp)))
    (hT0 : T ≠ 0) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => EuclideanSpace ℂ (Fin k)) p),
      IsClosed (M : Set (lp (fun _ : ℤ => EuclideanSpace ℂ (Fin k)) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => EuclideanSpace ℂ (Fin k)) p →L[ℂ]
          lp (fun _ : ℤ => EuclideanSpace ℂ (Fin k)) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  let a : ℤ → EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) := fun n =>
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A n))
  have ha : ∀ n ξ, a n ξ = WithLp.toLp 2 ((A n).mulVec ξ.ofLp) := fun n ξ => rfl
  exact finite_multiplicity_hyperinvariant a T
    (coord_of_single hp a T fun n v => by rw [hT, ha]) hT0

/-- Matrix weights in the coordinate formulation of Theorem 4, including `p = ∞`.
At this endpoint a formula on finitely supported vectors alone does not determine `T`. -/
theorem matrix_coordinate_hyperinvariant (k : ℕ) (A : ℤ → Matrix (Fin k) (Fin k) ℂ)
    (T : lp (fun _ : ℤ => EuclideanSpace ℂ (Fin k)) p →L[ℂ]
      lp (fun _ : ℤ => EuclideanSpace ℂ (Fin k)) p)
    (hT : ∀ (x : lp (fun _ : ℤ => EuclideanSpace ℂ (Fin k)) p) (n : ℤ),
      T x (n + 1) = WithLp.toLp 2 ((A n).mulVec (x n).ofLp)) (hT0 : T ≠ 0) :
    HasNHS T :=
  finite_multiplicity_hyperinvariant
    (fun n => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A n))) T hT hT0

end thm4text

/-! ## 5. Common part of Theorem 5, case (ii), for discrete and for locally compact groups -/

/-- an intersection of kernels of continuous functionals is closed -/
lemma Scalar.isClosed_iInf_ker {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ι : Type*}
    (φ : ι → E →L[𝕜] 𝕜) :
    IsClosed ((⨅ i, LinearMap.ker (φ i : E →ₗ[𝕜] 𝕜) : Submodule 𝕜 E) : Set E) := by
  have h3 : ((⨅ i, LinearMap.ker (φ i : E →ₗ[𝕜] 𝕜) : Submodule 𝕜 E) : Set E) =
      ⋂ i, (φ i) ⁻¹' {0} := by
    ext z
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, ContinuousLinearMap.coe_coe]
  rw [h3]
  exact isClosed_iInter fun i => isClosed_singleton.preimage (φ i).continuous

lemma isClosed_iInf_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    (φ : ι → E →L[ℂ] ℂ) :
    IsClosed ((⨅ i, LinearMap.ker (φ i : E →ₗ[ℂ] ℂ) : Submodule ℂ E) : Set E) :=
  Scalar.isClosed_iInf_ker (𝕜 := ℂ) φ

/-- The common part of Theorem 5, case (ii), for discrete and for general groups.
`E n` stands for the indicator function of `U h ^ n`, `φ s k` for `F ↦ ∫_{s⁻¹ U h ^ k} F`,
`η` for the factor by which right translation by `h` changes the measure. The subspace `M`
consists of the `F` with `∑ₖ y k η ^ (-k) φ s k F = 0` for all `s`, where `y` comes from
Theorem 1. -/
lemma Scalar.group_core {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {G : Type*} [Group G] (φ : G → ℤ → E →L[𝕜] 𝕜) (e : ℤ → E) (η : ℝ) (hη : 0 < η)
    (v : ℤ → ℝ) (hv : ∀ n, 0 < v n) (C : ℝ) (hv1 : ∀ n, v (n + 1) ≤ C * v n)
    (hv2 : ∀ n, v n ≤ C * v (n + 1)) (K : ℝ) (he : ∀ n, ‖e n‖ ≤ K * v n) (K' : G → ℝ)
    (hφ : ∀ s k, ‖φ s k‖ ≤ K' s * (η ^ k / v k)) (c : G → ℤ → 𝕜)
    (hc : ∀ s n m, φ s (n + m) (e n) = ((η ^ n : ℝ) : 𝕜) * c s m)
    (hc0 : c 1 0 ≠ 0) (hc1 : ∀ m, m ≠ 0 → c 1 m = 0) :
    ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ t : G, ∀ F' : E, (∀ s k, φ s k F' = φ (s * t) k F) → F' ∈ M := by
  classical
  have hηn : ∀ n : ℤ, 0 < η ^ n := fun n => zpow_pos hη n
  have hηc : ∀ k : ℤ, ((η ^ k : ℝ) : 𝕜) ≠ 0 := fun k => RCLike.ofReal_ne_zero.mpr (hηn k).ne'
  obtain ⟨f, y, hf0, hy0, hf, hy, hfy⟩ := Scalar.exists_pair (𝕜 := 𝕜) v hv C hv1 hv2
  -- entries for `s = 1`
  have hd : ∀ n k, φ 1 k (e n) = if k = n then ((η ^ n : ℝ) : 𝕜) * c 1 0 else 0 := by
    intro n k
    have h1 := hc 1 n (k - n)
    rw [add_sub_cancel] at h1
    rw [h1]
    by_cases hk : k = n
    · rw [ite_eq_left hk, hk, sub_self]
    · rw [ite_eq_right hk, hc1 _ (sub_ne_zero.2 hk), mul_zero]
  -- the two series
  let X : ℤ → E := fun n => f n • e n
  let ξ : G → ℤ → E →L[𝕜] 𝕜 := fun s k => (y k * ((η ^ k : ℝ) : 𝕜)⁻¹) • φ s k
  have hXs : Summable fun n => ‖X n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hf.mul_left K)
    simp only [X]
    rw [norm_smul]
    calc ‖f n‖ * ‖e n‖ ≤ ‖f n‖ * (K * v n) := mul_le_mul_of_nonneg_left (he n) (norm_nonneg _)
      _ = _ := by ring
  have hξs : ∀ s, Summable fun k => ‖ξ s k‖ := by
    intro s
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun k => ?_) (hy.mul_left (K' s))
    simp only [ξ]
    have h1 := hηn k
    rw [norm_smul, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos h1]
    calc ‖y k‖ * (η ^ k)⁻¹ * ‖φ s k‖ ≤ ‖y k‖ * (η ^ k)⁻¹ * (K' s * (η ^ k / v k)) :=
          mul_le_mul_of_nonneg_left (hφ s k) (by positivity)
      _ = _ := by field_simp
  obtain ⟨F0, hF0⟩ := Summable.of_norm hXs
  choose ℓ hℓ using fun s => Summable.of_norm (hξs s)
  have hℓa : ∀ s F, HasSum (fun k => ξ s k F) (ℓ s F) := by
    intro s F
    have h1 := (ContinuousLinearMap.apply 𝕜 𝕜 F).hasSum (hℓ s)
    simpa only [ContinuousLinearMap.apply_apply] using h1
  -- the annihilation
  have key : ∀ s, ℓ s F0 = 0 := by
    intro s
    have h0 : ∀ n m, ξ s (n + m) (X n) =
        c s m * ((η ^ m : ℝ) : 𝕜)⁻¹ * (f n * y (n + m)) := by
      intro n m
      simp only [X, ξ]
      rw [map_smul, smul_eq_mul, smul_apply, smul_eq_mul, hc, zpow_add₀ hη.ne']
      have h1 := hηc n
      have h2 := hηc m
      push_cast at h1 h2 ⊢
      field_simp
    exact Scalar.toeplitz_sum_zero (𝕜 := 𝕜) hfy X (ξ s) hXs (hξs s) _ h0 hF0 (hℓ s)
  let M : Submodule 𝕜 E := ⨅ s : G, LinearMap.ker (ℓ s : E →ₗ[𝕜] 𝕜)
  have hM : ∀ F, F ∈ M ↔ ∀ s, ℓ s F = 0 := by
    intro F
    simp only [M, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨M, Scalar.isClosed_iInf_ker (𝕜 := 𝕜) ℓ, ?_, ?_, ?_⟩
  · -- `0 ≠ F0 ∈ M`
    intro hbot
    have h1 : F0 ∈ M := (hM F0).2 key
    rw [hbot, Submodule.mem_bot] at h1
    obtain ⟨n0, hn0⟩ : ∃ n, f n ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf0 (funext hcon)
    have h2 := (φ 1 n0).hasSum hF0
    rw [h1, map_zero] at h2
    have h3 : HasSum (fun n => φ 1 n0 (X n)) (φ 1 n0 (X n0)) := by
      refine hasSum_single n0 fun n hn => ?_
      simp only [X]
      rw [map_smul, hd, ite_eq_right (Ne.symm hn), smul_zero]
    have h4 := h3.unique h2
    simp only [X] at h4
    rw [map_smul, hd, ite_eq_left rfl, smul_eq_mul] at h4
    exact mul_ne_zero hn0 (mul_ne_zero (hηc n0) hc0) h4
  · -- `e n0 ∉ M`
    intro htop
    obtain ⟨n0, hn0⟩ : ∃ n, y n ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy0 (funext hcon)
    have h1 : e n0 ∈ M := by rw [htop]; exact Submodule.mem_top
    have h2 := hℓa 1 (e n0)
    rw [(hM _).1 h1 1] at h2
    have h3 : HasSum (fun k => ξ 1 k (e n0)) (ξ 1 n0 (e n0)) := by
      refine hasSum_single n0 fun k hk => ?_
      simp only [ξ]
      rw [smul_apply, hd, ite_eq_right hk, smul_zero]
    have h4 := h3.unique h2
    simp only [ξ] at h4
    rw [smul_apply, hd, ite_eq_left rfl, smul_eq_mul] at h4
    exact mul_ne_zero (mul_ne_zero hn0 (inv_ne_zero (hηc n0))) (mul_ne_zero (hηc n0) hc0) h4
  · -- invariance
    intro F hF t F' hF'
    rw [hM] at hF ⊢
    intro s
    refine (hℓa s F').unique ?_
    have h1 := hℓa (s * t) F
    rw [hF (s * t)] at h1
    have h2 : (fun k => ξ s k F') = fun k => ξ (s * t) k F := by
      funext k
      simp only [ξ]
      rw [smul_apply, smul_apply, hF']
    rw [h2]
    exact h1

lemma group_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {G : Type*} [Group G] (φ : G → ℤ → E →L[ℂ] ℂ) (e : ℤ → E) (η : ℝ) (hη : 0 < η)
    (v : ℤ → ℝ) (hv : ∀ n, 0 < v n) (C : ℝ) (hv1 : ∀ n, v (n + 1) ≤ C * v n)
    (hv2 : ∀ n, v n ≤ C * v (n + 1)) (K : ℝ) (he : ∀ n, ‖e n‖ ≤ K * v n) (K' : G → ℝ)
    (hφ : ∀ s k, ‖φ s k‖ ≤ K' s * (η ^ k / v k)) (c : G → ℤ → ℂ)
    (hc : ∀ s n m, φ s (n + m) (e n) = ((η ^ n : ℝ) : ℂ) * c s m)
    (hc0 : c 1 0 ≠ 0) (hc1 : ∀ m, m ≠ 0 → c 1 m = 0) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ t : G, ∀ F' : E, (∀ s k, φ s k F' = φ (s * t) k F) → F' ∈ M :=
  Scalar.group_core (𝕜 := ℂ) φ e η hη v hv C hv1 hv2 K he K' hφ c hc hc0 hc1

/-! ## 6. The weighted space `ℓ^p(G, w)` of a discrete group -/

/-- The complex numbers, with the norm `z ↦ c * |z|` (`c > 0`). -/
def WC (_c : {c : ℝ // 0 < c}) : Type := ℂ

namespace WC
variable (c : {c : ℝ // 0 < c})

instance : AddCommGroup (WC c) := inferInstanceAs (AddCommGroup ℂ)
instance : Module ℂ (WC c) := inferInstanceAs (Module ℂ ℂ)

/-- the identity `ℂ → WC c` -/
def of : ℂ ≃ₗ[ℂ] WC c := LinearEquiv.refl ℂ ℂ

/-- `z ↦ c z` as an additive map, used to pull back the norm -/
def scale : WC c →ₗ[ℂ] ℂ := ((c : ℝ) : ℂ) • (of c).symm.toLinearMap

lemma scale_inj : Function.Injective (scale c) := by
  intro x y h
  have hc : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast c.2.ne'
  have h1 : ((c : ℝ) : ℂ) * (of c).symm x = ((c : ℝ) : ℂ) * (of c).symm y := h
  exact (of c).symm.injective (mul_left_cancel₀ hc h1)

instance : NormedAddCommGroup (WC c) :=
  NormedAddCommGroup.induced (WC c) ℂ (scale c) (scale_inj c)

lemma norm_of (z : ℂ) : ‖of c z‖ = (c : ℝ) * ‖z‖ := by
  show ‖((c : ℝ) : ℂ) * z‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c.2]

instance : NormedSpace ℂ (WC c) := NormedSpace.induced ℂ (WC c) ℂ (scale c)

instance : CompleteSpace (WC c) :=
  have : FiniteDimensional ℂ (WC c) := LinearEquiv.finiteDimensional (of c)
  FiniteDimensional.completeSpace ℂ (WC c)

end WC

section weighted
variable {G : Type*}

/-- The weighted space `ℓ^p(G, w)`: functions `a : G → ℂ` with
`‖a‖ = (∑ g, (w g * |a g|) ^ p) ^ (1/p) < ∞` (see `wlp_norm_rpow`, `wlp_exists`, `wlp_norm_top`). -/
abbrev Wlp (w : G → ℝ) (hw : ∀ g, 0 < w g) (p : ℝ≥0∞) := lp (fun g : G => WC ⟨w g, hw g⟩) p

variable {w : G → ℝ} {hw : ∀ g, 0 < w g} {p : ℝ≥0∞}

/-- the value `a g` as a complex number -/
def val (a : Wlp w hw p) (g : G) : ℂ := (WC.of ⟨w g, hw g⟩).symm (a g)

lemma norm_coord (a : Wlp w hw p) (g : G) : ‖a g‖ = w g * ‖val a g‖ := by
  have h1 := WC.norm_of ⟨w g, hw g⟩ (val a g)
  rw [← h1]
  unfold val
  rw [LinearEquiv.apply_symm_apply]

lemma val_ext {a b : Wlp w hw p} (h : ∀ g, val a g = val b g) : a = b := by
  apply lp.ext
  funext g
  exact (WC.of ⟨w g, hw g⟩).symm.injective (h g)

/-- the vector space operations of `ℓ^p(G, w)` are the pointwise ones -/
lemma val_add (a b : Wlp w hw p) (g : G) : val (a + b) g = val a g + val b g := rfl

lemma val_smul (z : ℂ) (a : Wlp w hw p) (g : G) : val (z • a) g = z * val a g := rfl

/-- the norm of `ℓ^p(G, w)`, `p < ∞` -/
lemma wlp_norm_rpow (hp : 0 < p.toReal) (a : Wlp w hw p) :
    ‖a‖ ^ p.toReal = ∑' g, (w g * ‖val a g‖) ^ p.toReal := by
  rw [lp.norm_rpow_eq_tsum hp]
  exact tsum_congr fun g => by rw [norm_coord]

/-- the norm of `ℓ^∞(G, w)` -/
lemma wlp_norm_top (a : Wlp w hw ⊤) : ‖a‖ = ⨆ g, w g * ‖val a g‖ := by
  rw [lp.norm_eq_ciSup]
  exact iSup_congr fun g => norm_coord a g

/-- every `F : G → ℂ` with `∑ (w |F|)^p < ∞` belongs to `ℓ^p(G, w)`, `p < ∞` -/
lemma wlp_exists (hp : 0 < p.toReal) (F : G → ℂ)
    (hF : Summable fun g => (w g * ‖F g‖) ^ p.toReal) :
    ∃ a : Wlp w hw p, ∀ g, val a g = F g := by
  refine ⟨⟨fun g => WC.of ⟨w g, hw g⟩ (F g), ?_⟩, fun g => ?_⟩
  · refine (memℓp_gen_iff hp).2 (hF.congr fun g => ?_)
    rw [WC.norm_of]
  · exact (WC.of ⟨w g, hw g⟩).symm_apply_apply _

/-- every `F : G → ℂ` with `w |F|` bounded belongs to `ℓ^∞(G, w)` -/
lemma wlp_exists_top (F : G → ℂ) (hF : BddAbove (Set.range fun g => w g * ‖F g‖)) :
    ∃ a : Wlp w hw ⊤, ∀ g, val a g = F g := by
  refine ⟨⟨fun g => WC.of ⟨w g, hw g⟩ (F g), memℓp_infty ?_⟩, fun g => ?_⟩
  · have h1 : (fun g => ‖WC.of ⟨w g, hw g⟩ (F g)‖) = fun g => w g * ‖F g‖ := by
      funext g
      rw [WC.norm_of]
    rw [h1]
    exact hF
  · exact (WC.of ⟨w g, hw g⟩).symm_apply_apply _

lemma wlp_summable (hp : 0 < p.toReal) (a : Wlp w hw p) :
    Summable fun g => (w g * ‖val a g‖) ^ p.toReal := by
  refine ((memℓp_gen_iff hp).1 a.memℓp).congr fun g => ?_
  rw [norm_coord]

end weighted

/-! ## 7. Theorem 5 for discrete groups -/

section weighted2
variable {G : Type*} {w : G → ℝ} {hw : ∀ g, 0 < w g} {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

lemma val_bound (a : Wlp w hw p) (g : G) : ‖val a g‖ ≤ (w g)⁻¹ * ‖a‖ := by
  have h1 := lp.norm_apply_le_norm p_ne_zero a g
  rw [norm_coord] at h1
  have h2 := hw g
  rw [inv_mul_eq_div, le_div_iff₀ h2, mul_comm]
  exact h1

/-- evaluation at `g` as a continuous functional on `ℓ^p(G, w)` -/
def ev (w : G → ℝ) (hw : ∀ g, 0 < w g) (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (g : G) :
    Wlp w hw p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => val a g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (w g)⁻¹ (fun a => val_bound a g)

lemma ev_apply (g : G) (a : Wlp w hw p) : ev w hw p g a = val a g := rfl

lemma norm_ev_le (g : G) : ‖ev w hw p g‖ ≤ (w g)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 (hw g).le) _

variable [DecidableEq G]

/-- the point mass `z δ_g` -/
def pt (w : G → ℝ) (hw : ∀ g, 0 < w g) (p : ℝ≥0∞) (g : G) (z : ℂ) : Wlp w hw p :=
  lp.single p g (WC.of ⟨w g, hw g⟩ z)

omit hp1 in
lemma val_pt (g : G) (z : ℂ) (g' : G) : val (pt w hw p g z) g' = if g' = g then z else 0 := by
  unfold val pt
  by_cases h : g' = g
  · subst h
    rw [lp.single_apply_self, ite_eq_left rfl, LinearEquiv.symm_apply_apply]
  · rw [lp.single_apply_ne _ _ _ h, map_zero, ite_eq_right h]

lemma norm_pt (g : G) (z : ℂ) : ‖pt w hw p g z‖ = w g * ‖z‖ := by
  unfold pt
  rw [lp.norm_single (E := fun g : G => WC ⟨w g, hw g⟩) (lt_of_lt_of_le zero_lt_one hp1.out),
    WC.norm_of]

end weighted2

section group
variable {G : Type*} [Group G]

/-- **Theorem 5 for discrete groups.** `G` any nontrivial group (discrete topology, counting
measure), `w > 0` with `sup_x w (s x) / w x < ∞` for each `s`.  For `1 ≤ p ≤ ∞` the space
`ℓ^p(G, w)` has a closed subspace, neither `0` nor everything, which contains with `a` every left
translate `g ↦ a (s⁻¹ g)`. -/
theorem discrete_group_left_invariant_subspace [Nontrivial G] (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    (w : G → ℝ) (hw : ∀ g, 0 < w g) (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ M : Submodule ℂ (Wlp w hw p), IsClosed (M : Set (Wlp w hw p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ a ∈ M, ∀ s : G, ∀ b : Wlp w hw p, (∀ g, val b g = val a (s⁻¹ * g)) → b ∈ M := by
  classical
  obtain ⟨h, hh⟩ := exists_ne (1 : G)
  by_cases hfin : IsOfFinOrder h
  · -- (i) a nontrivial finite subgroup: functions constant on the cosets `x ⟨h⟩`
    let M : Submodule ℂ (Wlp w hw p) :=
      ⨅ g : G, LinearMap.ker (ev w hw p (g * h) - ev w hw p g : Wlp w hw p →ₗ[ℂ] ℂ)
    have hM : ∀ a, a ∈ M ↔ ∀ g, val a (g * h) = val a g := by
      intro a
      simp only [M, Submodule.mem_iInf, LinearMap.mem_ker]
      refine forall_congr' fun g => ?_
      rw [LinearMap.sub_apply, sub_eq_zero]
      rfl
    refine ⟨M, isClosed_iInf_ker fun g => ev w hw p (g * h) - ev w hw p g, ?_, ?_, ?_⟩
    · -- the indicator function of `⟨h⟩`
      let F : G → ℂ := fun g => if g ∈ Subgroup.zpowers h then 1 else 0
      have hF : ∀ g, F (g * h) = F g := by
        intro g
        have h1 : g * h ∈ Subgroup.zpowers h ↔ g ∈ Subgroup.zpowers h :=
          Subgroup.mul_mem_cancel_right _ (Subgroup.mem_zpowers h)
        simp only [F, h1]
      have hmem : Memℓp (fun g => WC.of ⟨w g, hw g⟩ (F g)) p := by
        refine (memℓp_zero ?_).of_exponent_ge zero_le
        have hfin' : Finite (Subgroup.zpowers h) := hfin.finite_zpowers
        refine (Set.toFinite (Subgroup.zpowers h : Set G)).subset fun g hg => ?_
        by_contra hcon
        apply hg
        have h1 : F g = 0 := ite_eq_right hcon
        rw [h1, map_zero]
      let a : Wlp w hw p := ⟨fun g => WC.of ⟨w g, hw g⟩ (F g), hmem⟩
      have ha : ∀ g, val a g = F g := fun g => (WC.of ⟨w g, hw g⟩).symm_apply_apply _
      intro hbot
      have h1 : a ∈ M := (hM a).2 fun g => by rw [ha, ha, hF]
      rw [hbot, Submodule.mem_bot] at h1
      have h2 := ha 1
      rw [h1] at h2
      have h3 : F 1 = 1 := ite_eq_left (Subgroup.one_mem _)
      rw [h3] at h2
      exact zero_ne_one h2
    · intro htop
      have h1 : pt w hw p (1 : G) 1 ∈ M := by rw [htop]; exact Submodule.mem_top
      have h2 := (hM _).1 h1 1
      rw [val_pt, val_pt, one_mul, ite_eq_right hh, ite_eq_left rfl] at h2
      exact zero_ne_one h2
    · intro a ha s b hb
      rw [hM] at ha ⊢
      intro g
      rw [hb, hb, ← mul_assoc, ha]
  · -- (ii) `⟨h⟩ ≅ ℤ`
    have hinj : Function.Injective fun n : ℤ => h ^ n :=
      injective_zpow_iff_not_isOfFinOrder.2 hfin
    choose Cs hCs using hW
    obtain ⟨M, hMc, hM0, hM1, hMi⟩ := group_core
      (fun (s : G) (k : ℤ) => ev w hw p (s⁻¹ * h ^ k)) (fun n => pt w hw p (h ^ n) 1) 1 one_pos
      (fun n => w (h ^ n)) (fun n => hw _) (max (Cs h) (Cs h⁻¹))
      (fun n => by
        have h1 := hCs h (h ^ n)
        rw [← zpow_one_add, add_comm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _).le))
      (fun n => by
        have h1 := hCs h⁻¹ (h ^ (n + 1))
        rw [add_comm, zpow_one_add, inv_mul_cancel_left, ← zpow_one_add, add_comm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw _).le))
      1 (fun n => by rw [norm_pt, norm_one, mul_one, one_mul]) Cs
      (fun s k => by
        have h2 := hCs s (s⁻¹ * h ^ k)
        rw [mul_inv_cancel_left] at h2
        have h3 := hw (s⁻¹ * h ^ k)
        have h4 := hw (h ^ k)
        refine (norm_ev_le _).trans ?_
        rw [one_zpow, mul_one_div, inv_eq_one_div, div_le_div_iff₀ h3 h4, one_mul]
        exact h2)
      (fun s m => if h ^ m = s then 1 else 0)
      (fun s n m => by
        have h1 : s⁻¹ * h ^ (n + m) = h ^ n ↔ h ^ m = s := by
          rw [inv_mul_eq_iff_eq_mul, add_comm, zpow_add, mul_left_inj]
        simp only [ev_apply, val_pt, h1, one_zpow, Complex.ofReal_one, one_mul])
      (by simp)
      (fun m hm => by
        refine ite_eq_right fun h1 => hm (hinj ?_)
        show h ^ m = h ^ (0 : ℤ)
        rw [h1, zpow_zero])
    refine ⟨M, hMc, hM0, hM1, fun a ha t b hb => hMi a ha t b fun s k => ?_⟩
    rw [ev_apply, ev_apply, hb, mul_inv_rev, mul_assoc]

end group

/-! ## 8. Bounded shifts and discrete translations -/

section checks

lemma memℓp_comp_equiv {α β V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞} (σ : α ≃ β) {F : β → V}
    (hF : Memℓp (E := fun _ : β => V) F p) : Memℓp (E := fun _ : α => V) (fun i => F (σ i)) p := by
  rcases p.trichotomy with rfl | rfl | hp
  · refine memℓp_zero ?_
    exact (hF.finite_dsupport).preimage (σ.injective.injOn)
  · refine memℓp_infty ?_
    obtain ⟨C, hC⟩ := hF.bddAbove
    refine ⟨C, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hC ⟨σ i, rfl⟩
  · refine (memℓp_gen_iff hp).2 ?_
    exact (σ.summable_iff (f := fun j => ‖F j‖ ^ p.toReal)).2 ((memℓp_gen_iff hp).1 hF)

lemma norm_comp_equiv {α β V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]
    (σ : α ≃ β) (x : lp (fun _ : β => V) p) (y : lp (fun _ : α => V) p) (h : ∀ i, y i = x (σ i)) :
    ‖y‖ = ‖x‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · exact absurd rfl p_ne_zero
  · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup, ← σ.iSup_comp]
    exact iSup_congr fun i => by rw [h]
  · rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp, ← σ.tsum_eq]
    congr 1
    exact tsum_congr fun i => by rw [h]

/-- For every bounded family `a n` of operators on the fibre there is a bounded operator `T` on
`ℓ^p(ℤ, V)` as in Theorem 4. -/
lemma exists_shift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (p : ℝ≥0∞)
    [hp1 : Fact (1 ≤ p)] (a : ℤ → V →L[ℂ] V) (K : ℝ) (ha : ∀ n, ‖a n‖ ≤ K) :
    ∃ T : lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p,
      ∀ (x : lp (fun _ : ℤ => V) p) (n : ℤ), T x (n + 1) = a n (x n) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (ha 0)
  let R : lp (fun _ : ℤ => V) p →L[ℂ] lp (fun _ : ℤ => V) p :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun n => x (Equiv.subRight (1 : ℤ) n),
          memℓp_comp_equiv (Equiv.subRight (1 : ℤ)) x.memℓp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 (fun x => by
          rw [one_mul]
          exact (norm_comp_equiv (Equiv.subRight (1 : ℤ)) x _ fun _ => rfl).le)
  refine ⟨R ∘L lp.mapCLM p a hK ha, fun x n => ?_⟩
  show a (n + 1 - 1) (x (n + 1 - 1)) = a n (x n)
  rw [add_sub_cancel_right]

variable {G : Type*} [Group G]

/-- Left translation by `s` is a bounded operator on `ℓ^p(G, w)`, of norm at most
`C = sup_x w (s x) / w x`. -/
theorem exists_left_translation (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (w : G → ℝ) (hw : ∀ g, 0 < w g)
    (s : G) (C : ℝ) (hC : ∀ x, w (s * x) ≤ C * w x) :
    ∃ L : Wlp w hw p →L[ℂ] Wlp w hw p, (∀ a g, val (L a) g = val a (s⁻¹ * g)) ∧ ‖L‖ ≤ C := by
  have hC0 : 0 ≤ C := by
    have h1 := hC 1
    have h2 := hw (s * 1)
    have h3 := hw 1
    by_contra h
    push Not at h
    nlinarith
  have key : ∀ (a : Wlp w hw p) (g : G),
      ‖WC.of ⟨w g, hw g⟩ (val a (s⁻¹ * g))‖ ≤ C * ‖a (s⁻¹ * g)‖ := by
    intro a g
    rw [WC.norm_of, norm_coord, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := hC (s⁻¹ * g)
    rwa [mul_inv_cancel_left] at this
  have hN : ∀ a : Wlp w hw p, Memℓp (E := fun _ : G => ℝ) (fun g => ‖a (s⁻¹ * g)‖) p := by
    intro a
    exact memℓp_comp_equiv (V := ℝ) (Equiv.mulLeft s⁻¹) (F := fun g => ‖a g‖) a.memℓp.norm
  have hmem : ∀ a : Wlp w hw p, Memℓp (fun g => WC.of ⟨w g, hw g⟩ (val a (s⁻¹ * g))) p := by
    intro a
    refine ((hN a).const_mul C).mono fun g => ?_
    exact key a g
  let L : Wlp w hw p →ₗ[ℂ] Wlp w hw p :=
    { toFun := fun a => ⟨fun g => WC.of ⟨w g, hw g⟩ (val a (s⁻¹ * g)), hmem a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hb : ∀ a, ‖L a‖ ≤ C * ‖a‖ := by
    intro a
    let N : lp (fun _ : G => ℝ) p := ⟨fun g => ‖a (s⁻¹ * g)‖, hN a⟩
    let N0 : lp (fun _ : G => ℝ) p := lp.toNorm a
    have h1 : ‖N‖ = ‖a‖ := by
      rw [← lp.norm_toNorm (x := a)]
      exact norm_comp_equiv (Equiv.mulLeft s⁻¹) (lp.toNorm a) N fun g => rfl
    have h2 : ‖L a‖ ≤ ‖C • N‖ := by
      refine lp.norm_mono p_ne_zero fun g => ?_
      refine (key a g).trans ?_
      show C * ‖a (s⁻¹ * g)‖ ≤ ‖C * ‖a (s⁻¹ * g)‖‖
      exact Real.le_norm_self _
    refine h2.trans ?_
    rw [norm_smul, h1, Real.norm_eq_abs, abs_of_nonneg hC0]
  exact ⟨L.mkContinuous C hb, fun a g => rfl, L.mkContinuous_norm_le hC0 hb⟩

end checks

/-! ## 9. Discrete translations and scalar shifts -/

section corollaries

/-- **Theorem 5 for discrete groups, operator form**: the left translations `L s` are bounded
operators on `ℓ^p(G, w)` and have a common nontrivial closed invariant subspace. -/
theorem discrete_group_left_translations {G : Type*} [Group G] [Nontrivial G] (p : ℝ≥0∞)
    [hp1 : Fact (1 ≤ p)] (w : G → ℝ) (hw : ∀ g, 0 < w g)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ L : G → Wlp w hw p →L[ℂ] Wlp w hw p, (∀ s a g, val (L s a) g = val a (s⁻¹ * g)) ∧
      ∃ M : Submodule ℂ (Wlp w hw p), IsClosed (M : Set (Wlp w hw p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ s, ∀ a ∈ M, L s a ∈ M := by
  choose C hC using hW
  choose L hL _ using fun s => exists_left_translation p w hw s (C s) (hC s)
  obtain ⟨M, h1, h2, h3, h4⟩ :=
    discrete_group_left_invariant_subspace p w hw fun s => ⟨C s, hC s⟩
  exact ⟨L, hL, M, h1, h2, h3, fun s a ha => h4 a ha s (L s a) (hL s a)⟩

/-- The earlier theorem on `ℓ^p(ℤ)` (`TI.weighted_shift_hyperinvariant`, `p < ∞`) is a
special case of Theorem 3; in particular the hypotheses of Theorem 3 hold for the unit vectors. -/
theorem weighted_shift_of_gbws {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (a : ℤ → ℂ)
    (T : Lp p →L[ℂ] Lp p) (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n) (hT0 : T ≠ 0) :
    ∃ M : Submodule ℂ (Lp p), IsClosed (M : Set (Lp p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : Lp p →L[ℂ] Lp p, B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  classical
  have hsing : ∀ (j : ℤ) (c : ℂ), (lp.single p j c : Lp p) = c • lp.single p j (1 : ℂ) := by
    intro j c
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  refine gbws_hyperinvariant (fun n => (lp.single p n (1 : ℂ) : Lp p)) ?_ ?_
    (fun m => lp.evalCLM ℂ (fun _ : ℤ => ℂ) p m) ?_ 1 ?_ a T (T_single a T hT) hT0
  · intro n
    rw [lp.norm_single (E := fun _ : ℤ => ℂ) (lt_of_lt_of_le zero_lt_one hp1.out), norm_one]
  · rw [eq_top_iff]
    intro x _
    refine mem_closure_of_tendsto (lp.hasSum_single hp x) (Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [hsing]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro m n
    show (lp.single p n (1 : ℂ) : Lp p) m = _
    by_cases h : n = m
    · subst h; rw [lp.single_apply_self, ite_eq_left rfl]
    · rw [lp.single_apply_ne _ _ _ (Ne.symm h), ite_eq_right h]
  · intro n
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact lp.norm_apply_le_norm p_ne_zero x n

/-- The unweighted shift on `ℓ²(ℤ, ℂ³)` satisfies the hypotheses of Theorem 4. -/
example : ∃ T : lp (fun _ : ℤ => EuclideanSpace ℂ (Fin 3)) 2 →L[ℂ]
      lp (fun _ : ℤ => EuclideanSpace ℂ (Fin 3)) 2,
    T ≠ 0 ∧ ∀ (n : ℤ) (ξ : EuclideanSpace ℂ (Fin 3)),
      T (lp.single 2 n ξ) =
        lp.single 2 (n + 1) (WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec ξ.ofLp)) := by
  obtain ⟨T, hT⟩ := exists_shift (V := EuclideanSpace ℂ (Fin 3)) 2 (fun _ => 1) ‖(1 :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))‖ (fun _ => le_rfl)
  have h1 := T_singleV (fun _ => 1) T hT
  refine ⟨T, ?_, ?_⟩
  · intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℂ (Fin 3))
    have h2 := h1 0 v
    rw [h0, zero_apply] at h2
    exact single_ne_zeroV (p := 2) (0 + 1) v hv h2.symm
  · intro n ξ
    rw [h1, Matrix.one_mulVec]
    rfl

end corollaries

/-! ## 10. Corollaries: Theorem 3 on a Hilbert space, Corollary 2 for `c₀(ℤ, w)`, unicellular shifts -/

section furtherCorollaries
open scoped ZeroAtInfty

/-- Theorem 3 on a Hilbert space with an orthonormal basis `b` indexed by `ℤ`: every nonzero
bilateral weighted shift `A (b n) = α n • b (n+1)` has a nontrivial closed hyperinvariant
subspace. -/
theorem hilbert_weighted_shift_hyperinvariant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ℤ ℂ H) (α : ℤ → ℂ)
    (A : H →L[ℂ] H) (hA : ∀ n, A (b n) = α n • b (n + 1)) (hA0 : A ≠ 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : H →L[ℂ] H, B ∘L A = A ∘L B → ∀ x ∈ M, B x ∈ M := by
  classical
  refine gbws_hyperinvariant (fun n => b n) (fun n => b.orthonormal.1 n) b.dense_span
    (fun m => innerSL ℂ (b m)) ?_ 1 ?_ α A hA hA0
  · intro m n
    rw [innerSL_apply_apply, orthonormal_iff_ite.1 b.orthonormal]
    simp only [eq_comm]
  · intro n
    rw [innerSL_apply_norm]
    exact (b.orthonormal.1 n).le

/-! ### Translation operators for Corollary 2 -/

namespace Scalar

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Weighted coordinates `u z n` separate points. Point masses and evaluation functionals
form a biorthogonal orbit for a translation by one. All translations commute with it,
so the same subspace works for every integer. -/
private lemma integer_translation_action {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1))
    (u : E → ℤ → 𝕜) (hu : ∀ x y, (∀ n, u x n = u y n) → x = y)
    (hev : ∀ n, ∃ φ : E →L[𝕜] 𝕜, (∀ x, φ x = u x n) ∧ ‖φ‖ ≤ (w n)⁻¹)
    (hpt : ∀ n, ∃ e : E, (∀ m, u e m = if n = m then 1 else 0) ∧ ‖e‖ ≤ w n)
    (hT : ∀ k : ℤ, ∃ T : E →L[𝕜] E, ∀ x n, u (T x) n = u x (n - k)) :
    ∃ T : ℤ → E →L[𝕜] E, (∀ k x n, u (T k x) n = u x (n - k)) ∧
      T 0 = ContinuousLinearMap.id 𝕜 _ ∧ (∀ k l, T k ∘L T l = T (k + l)) ∧
      ∃ M : Submodule 𝕜 E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ k, T k '' (M : Set E) = M := by
  choose T hT using hT
  choose φ hφ hφn using hev
  choose e he hen using hpt
  have hzero : T 0 = ContinuousLinearMap.id 𝕜 _ := by
    ext1 x
    exact hu _ _ fun n => by rw [hT, sub_zero, ContinuousLinearMap.id_apply]
  have hadd : ∀ k l, T k ∘L T l = T (k + l) := by
    intro k l
    ext1 x
    exact hu _ _ fun n => by rw [ContinuousLinearMap.comp_apply, hT, hT, hT, sub_sub]
  have hAx : ∀ n, T 1 (e n) = e (n + 1) := by
    intro n
    refine hu _ _ fun m => ?_
    simp only [hT, he, eq_sub_iff_add_eq]
  obtain ⟨M, hMc, hM₀, hM₁, hi⟩ :=
    hasNHS_of_shift (T 1) e φ hAx (fun n z => by rw [hφ, hT, add_sub_cancel_right, hφ])
      (fun m n => by rw [hφ, he]) w hw C h1 h2 1
      (fun n => by rw [one_mul]; exact hen n) (fun n => by rw [one_div]; exact hφn n)
  have hM (k : ℤ) : ∀ x ∈ M, T k x ∈ M :=
    hi (T k) (by rw [hadd, hadd, add_comm])
  refine ⟨T, hT, hzero, hadd, M, hMc, hM₀, hM₁, fun k => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hM k x hx
  · intro x hx
    refine ⟨T (-k) x, hM _ x hx, ?_⟩
    rw [← ContinuousLinearMap.comp_apply, hadd, add_neg_cancel, hzero,
      ContinuousLinearMap.id_apply]

/-- Conjugating translation by `a ↦ a w` gives a shift followed by a bounded multiplier. -/
private lemma translation_multiplier (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) (k : ℤ) :
    ∃ d : ℤ → 𝕜, ∃ B : ℝ, 0 ≤ B ∧ (∀ n, ‖d n‖ ≤ B) ∧
      ∀ n z, d n * z / (w n : 𝕜) = z / (w (n - k) : 𝕜) := by
  have hC : 1 ≤ max C 1 := le_max_right _ _
  have h1' : ∀ n, w (n + 1) ≤ max C 1 * w n := fun n =>
    (h1 n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _).le)
  have h2' : ∀ n, w n ≤ max C 1 * w (n + 1) := fun n =>
    (h2 n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _).le)
  refine ⟨fun n => (w n : 𝕜) / (w (n - k) : 𝕜), max C 1 ^ k.natAbs,
    pow_nonneg (zero_le_one.trans hC) _, fun n => ?_, fun n z => ?_⟩
  · rw [norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos (hw _), abs_of_pos (hw _), div_le_iff₀ (hw _)]
    simpa only [sub_add_cancel] using ratio_int hC h1' h2' k (n - k)
  · have hn : (w n : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw n).ne'
    have hk : (w (n - k) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw (n - k)).ne'
    field_simp

/-- The unweighted scalar sequence space used for the coordinate model. -/
abbrev Lp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) := lp (fun _ : ℤ => 𝕜) p

/-- Corollary 2 on `ℓ^p` in the coordinates `x n = a n * w n`. All integer translations
are bounded and carry the same nontrivial closed subspace onto itself. -/
theorem lp_translation_action (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ T : ℤ → Lp 𝕜 p →L[𝕜] Lp 𝕜 p,
      (∀ k x n, T k x n / (w n : 𝕜) = x (n - k) / (w (n - k) : 𝕜)) ∧
      T 0 = ContinuousLinearMap.id 𝕜 _ ∧ (∀ k l, T k ∘L T l = T (k + l)) ∧
      ∃ M : Submodule 𝕜 (Lp 𝕜 p), IsClosed (M : Set (Lp 𝕜 p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ k, T k '' (M : Set (Lp 𝕜 p)) = M := by
  have hwc : ∀ n, (w n : 𝕜) ≠ 0 := fun n => RCLike.ofReal_ne_zero.mpr (hw n).ne'
  refine integer_translation_action w hw C h1 h2
    (fun (x : Lp 𝕜 p) n => x n / (w n : 𝕜)) ?_ ?_ ?_ ?_
  · intro x y h
    apply lp.ext
    funext n
    exact (div_left_inj₀ (hwc n)).1 (h n)
  · intro n
    let φ := (w n : 𝕜)⁻¹ • lp.evalCLM 𝕜 (fun _ : ℤ => 𝕜) p n
    have hφ (x : Lp 𝕜 p) : φ x = x n / (w n : 𝕜) := by
      rw [div_eq_inv_mul]
      rfl
    refine ⟨φ, hφ, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (hw n).le) ?_⟩
    intro x
    rw [hφ, norm_div, RCLike.norm_ofReal, abs_of_pos (hw n), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm p_ne_zero x n)
      (inv_nonneg.mpr (hw n).le)
  · intro n
    refine ⟨lp.single p n (w n : 𝕜), fun m => ?_, ?_⟩
    · by_cases h : n = m
      · subst m
        rw [lp.single_apply_self, div_self (hwc n), ite_eq_left rfl]
      · rw [lp.single_apply_ne _ _ _ (Ne.symm h), zero_div, ite_eq_right h]
    · rw [lp.norm_single (lt_of_lt_of_le zero_lt_one hp1.out),
        RCLike.norm_ofReal, abs_of_pos (hw n)]
  intro k
  obtain ⟨d, B, hB, hd, he⟩ := translation_multiplier (𝕜 := 𝕜) w hw C h1 h2 k
  have bound : ∀ (x : Lp 𝕜 p) n, ‖d n * x (n - k)‖ ≤ B * ‖x (n - k)‖ := by
    intro x n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _)
  let R : Lp 𝕜 p → Lp 𝕜 p := fun x =>
    ⟨fun n => x (n - k), memℓp_comp_equiv (Equiv.subRight k) x.memℓp⟩
  let L : Lp 𝕜 p →ₗ[𝕜] Lp 𝕜 p :=
    { toFun := fun x => ⟨fun n => d n * x (n - k),
        ((R x).memℓp.norm.const_mul B).mono (fun n => bound x n)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        exact mul_add _ _ _
      map_smul' := by
        intro z x
        apply lp.ext
        funext n
        exact mul_left_comm _ _ _ }
  have hb : ∀ x, ‖L x‖ ≤ B * ‖x‖ := by
    intro x
    have hR : ‖R x‖ = ‖x‖ := norm_comp_equiv (Equiv.subRight k) x (R x) fun _ => rfl
    have h : ‖L x‖ ≤ ‖B • lp.toNorm (R x)‖ := by
      refine lp.norm_mono p_ne_zero fun n => (bound x n).trans ?_
      exact Real.le_norm_self _
    rwa [norm_smul, lp.norm_toNorm, hR, Real.norm_eq_abs, abs_of_nonneg hB] at h
  exact ⟨L.mkContinuous B hb, fun x n => he n (x (n - k))⟩

/-- The corresponding bounded translation action on weighted `c₀`, again using
`x n = a n * w n`. -/
theorem c0_translation_action (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ T : ℤ → C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜),
      (∀ k x n, T k x n / (w n : 𝕜) = x (n - k) / (w (n - k) : 𝕜)) ∧
      T 0 = ContinuousLinearMap.id 𝕜 _ ∧ (∀ k l, T k ∘L T l = T (k + l)) ∧
      ∃ M : Submodule 𝕜 C₀(ℤ, 𝕜), IsClosed (M : Set C₀(ℤ, 𝕜)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ k, T k '' (M : Set C₀(ℤ, 𝕜)) = M := by
  have hwc : ∀ n, (w n : 𝕜) ≠ 0 := fun n => RCLike.ofReal_ne_zero.mpr (hw n).ne'
  refine integer_translation_action w hw C h1 h2
    (fun (x : C₀(ℤ, 𝕜)) n => x n / (w n : 𝕜)) ?_ ?_ ?_ ?_
  · intro x y h
    exact ZeroAtInftyContinuousMap.ext fun n => (div_left_inj₀ (hwc n)).1 (h n)
  · intro n
    let L : C₀(ℤ, 𝕜) →ₗ[𝕜] 𝕜 :=
      { toFun := fun x => x n / (w n : 𝕜)
        map_add' := fun x y => by rw [add_apply, add_div]
        map_smul' := fun c x => by
          rw [smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul, mul_div_assoc] }
    have hb : ∀ x, ‖L x‖ ≤ (w n)⁻¹ * ‖x‖ := by
      intro x
      show ‖x n / (w n : 𝕜)‖ ≤ _
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos (hw n), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm n) (inv_nonneg.2 (hw n).le)
    exact ⟨L.mkContinuous _ hb, fun x => rfl,
      L.mkContinuous_norm_le (inv_nonneg.2 (hw n).le) hb⟩
  · intro n
    let e : C₀(ℤ, 𝕜) :=
      { toFun := fun k => if n = k then (w n : 𝕜) else 0
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := by
          refine tendsto_const_nhds.congr' ?_
          rw [Filter.cocompact_eq_cofinite]
          filter_upwards [(Set.finite_singleton n).compl_mem_cofinite] with k hk
          exact (ite_eq_right (Ne.symm hk)).symm }
    refine ⟨e, fun m => ?_, ?_⟩
    · show (if n = m then (w n : 𝕜) else 0) / (w m : 𝕜) = _
      by_cases h : n = m
      · subst m
        rw [ite_eq_left rfl, div_self (hwc n), ite_eq_left rfl]
      · rw [ite_eq_right h, zero_div, ite_eq_right h]
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (hw n).le).2 fun k => ?_
    show ‖if n = k then (w n : 𝕜) else 0‖ ≤ w n
    split_ifs
    · rw [RCLike.norm_ofReal, abs_of_pos (hw n)]
    · rw [norm_zero]; exact (hw n).le
  intro k
  obtain ⟨d, B, hB, hd, he⟩ := translation_multiplier (𝕜 := 𝕜) w hw C h1 h2 k
  have bound : ∀ (x : C₀(ℤ, 𝕜)) n, ‖d n * x (n - k)‖ ≤ B * ‖x (n - k)‖ := by
    intro x n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _)
  let L : C₀(ℤ, 𝕜) →ₗ[𝕜] C₀(ℤ, 𝕜) :=
    { toFun := fun x =>
        { toFun := fun n => d n * x (n - k)
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            have hx := zero_at_infty x
            rw [Filter.cocompact_eq_cofinite] at hx ⊢
            have hk : Tendsto (fun n => x (n - k)) cofinite (𝓝 0) :=
              hx.comp (Equiv.subRight k).injective.tendsto_cofinite
            apply squeeze_zero_norm (bound x)
            simpa only [norm_zero, mul_zero] using hk.norm.const_mul B }
      map_add' := by
        intro x y
        exact ZeroAtInftyContinuousMap.ext fun _ => mul_add _ _ _
      map_smul' := by
        intro z x
        exact ZeroAtInftyContinuousMap.ext fun _ => mul_left_comm _ _ _ }
  have hb : ∀ x, ‖L x‖ ≤ B * ‖x‖ := by
    intro x
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := L x)]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => (bound x n).trans ?_
    exact mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm _) hB
  exact ⟨L.mkContinuous B hb, fun x n => he n (x (n - k))⟩

end Scalar

/-- Corollary 2 on `ℓ^p` in the coordinates `x n = a n * w n`. All integer translations
are bounded and carry the same nontrivial closed subspace onto itself. -/
theorem lp_translation_action (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ T : ℤ → Lp p →L[ℂ] Lp p,
      (∀ k x n, T k x n / (w n : ℂ) = x (n - k) / (w (n - k) : ℂ)) ∧
      T 0 = ContinuousLinearMap.id ℂ _ ∧ (∀ k l, T k ∘L T l = T (k + l)) ∧
      ∃ M : Submodule ℂ (Lp p), IsClosed (M : Set (Lp p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ k, T k '' (M : Set (Lp p)) = M :=
  Scalar.lp_translation_action p w hw C h1 h2

/-- Remark 13, the real version of Corollary 2 on `ℓ^p` (including `p = ∞`). -/
theorem real_lp_translation_action (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ T : ℤ → Scalar.Lp ℝ p →L[ℝ] Scalar.Lp ℝ p,
      (∀ k x n, T k x n / w n = x (n - k) / w (n - k)) ∧
      T 0 = ContinuousLinearMap.id ℝ _ ∧ (∀ k l, T k ∘L T l = T (k + l)) ∧
      ∃ M : Submodule ℝ (Scalar.Lp ℝ p), IsClosed (M : Set (Scalar.Lp ℝ p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ k, T k '' (M : Set (Scalar.Lp ℝ p)) = M :=
  Scalar.lp_translation_action (𝕜 := ℝ) p w hw C h1 h2

/-- The corresponding bounded translation action on weighted `c₀`, again using
`x n = a n * w n`. -/
theorem c0_translation_action (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ T : ℤ → C₀(ℤ, ℂ) →L[ℂ] C₀(ℤ, ℂ),
      (∀ k x n, T k x n / (w n : ℂ) = x (n - k) / (w (n - k) : ℂ)) ∧
      T 0 = ContinuousLinearMap.id ℂ _ ∧ (∀ k l, T k ∘L T l = T (k + l)) ∧
      ∃ M : Submodule ℂ C₀(ℤ, ℂ), IsClosed (M : Set C₀(ℤ, ℂ)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ k, T k '' (M : Set C₀(ℤ, ℂ)) = M :=
  Scalar.c0_translation_action w hw C h1 h2

/-- Remark 13, the real version of Corollary 2 on `c₀`. -/
theorem real_c0_translation_action (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ T : ℤ → C₀(ℤ, ℝ) →L[ℝ] C₀(ℤ, ℝ),
      (∀ k x n, T k x n / w n = x (n - k) / w (n - k)) ∧
      T 0 = ContinuousLinearMap.id ℝ _ ∧ (∀ k l, T k ∘L T l = T (k + l)) ∧
      ∃ M : Submodule ℝ C₀(ℤ, ℝ), IsClosed (M : Set C₀(ℤ, ℝ)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ k, T k '' (M : Set C₀(ℤ, ℝ)) = M :=
  Scalar.c0_translation_action (𝕜 := ℝ) w hw C h1 h2

/-- **Corollary 2 for `c₀(ℤ, w)`.** `x ∈ c₀(ℤ)` stands for the element `a n = x n / w n` of
`c₀(ℤ, w) = {a : a w ∈ c₀(ℤ)}`, `‖a‖ = sup |a n| w n`. -/
theorem exists_translation_invariant_subspace_c0 (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ M : Submodule ℂ C₀(ℤ, ℂ), IsClosed (M : Set C₀(ℤ, ℂ)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, ∀ k : ℤ, ∀ x' : C₀(ℤ, ℂ),
        (∀ n, x' n / (w n : ℂ) = x (n - k) / (w (n - k) : ℂ)) → x' ∈ M := by
  obtain ⟨T, hT, _, _, M, hMc, hM₀, hM₁, hM⟩ := c0_translation_action w hw C h1 h2
  refine ⟨M, hMc, hM₀, hM₁, fun x hx k x' hx' => ?_⟩
  have ht : T k x = x' := by
    refine ZeroAtInftyContinuousMap.ext fun n => ?_
    have hn : (w n : ℂ) ≠ 0 := by exact_mod_cast (hw n).ne'
    exact (div_left_inj₀ hn).1 ((hT k x n).trans (hx' n).symm)
  change x' ∈ (M : Set C₀(ℤ, ℂ))
  rw [← hM k]
  exact ⟨x, hx, ht⟩

/-- **Remark on unicellular shifts.** An invertible bilateral weighted shift on `ℓ^p(ℤ)`, `1 ≤ p < ∞`, is not
unicellular: it has two closed invariant subspaces neither of which contains the other. -/
theorem invertible_weighted_shift_not_unicellular {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a : ℤ → ℂ) (T : Lp p ≃L[ℂ] Lp p) (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n) :
    ∃ M N : Submodule ℂ (Lp p), IsClosed (M : Set (Lp p)) ∧ IsClosed (N : Set (Lp p)) ∧
      (∀ x ∈ M, T x ∈ M) ∧ (∀ x ∈ N, T x ∈ N) ∧ ¬ M ≤ N ∧ ¬ N ≤ M := by
  classical
  have hT0 : (T : Lp p →L[ℂ] Lp p) ≠ 0 := by
    intro h0
    have h1 : T (lp.single p 0 (1 : ℂ)) = 0 := congrArg (fun S : Lp p →L[ℂ] Lp p => S _) h0
    exact single_ne_zeroV (p := p) (0 : ℤ) (1 : ℂ) one_ne_zero
      (T.injective (h1.trans T.map_zero.symm))
  obtain ⟨E, hEc, hE0, hE1, hE⟩ := weighted_shift_hyperinvariant hp a (T : Lp p →L[ℂ] Lp p) hT hT0
  have hET : ∀ x ∈ E, T x ∈ E := hE (T : Lp p →L[ℂ] Lp p) rfl
  have hEs : ∀ x ∈ E, T.symm x ∈ E := by
    refine hE (T.symm : Lp p →L[ℂ] Lp p) ?_
    ext1 x
    show T.symm (T x) = T (T.symm x)
    rw [T.symm_apply_apply, T.apply_symm_apply]
  -- the sequences vanishing to the left of `k`
  let N : ℤ → Submodule ℂ (Lp p) := fun k =>
    ⨅ n : {n : ℤ // n < k}, LinearMap.ker (lp.evalCLM ℂ (fun _ : ℤ => ℂ) p n.1 : Lp p →ₗ[ℂ] ℂ)
  have hN : ∀ k x, x ∈ N k ↔ ∀ n, n < k → x n = 0 := by
    intro k x
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
    rfl
  have hNc : ∀ k, IsClosed (N k : Set (Lp p)) := fun k =>
    isClosed_iInf_ker fun n : {n : ℤ // n < k} => lp.evalCLM ℂ (fun _ : ℤ => ℂ) p n.1
  have hNT : ∀ k, ∀ x ∈ N k, T x ∈ N k := by
    intro k x hx
    rw [hN] at hx ⊢
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    rw [hT, hx m (by omega), mul_zero]
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k, ¬ E ≤ N k := by
    intro k hk
    have h2 : ∀ j : ℕ, ∀ x ∈ E, ∀ n : ℤ, n < k + j → x n = 0 := by
      intro j
      induction j with
      | zero =>
        intro x hx n hn
        exact (hN k x).1 (hk hx) n (by simpa using hn)
      | succ j ih =>
        intro x hx n hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
        have h3 := hT (T.symm x) m
        rw [T.apply_symm_apply] at h3
        rw [h3, ih _ (hEs x hx) m (by push_cast at hn; omega), mul_zero]
    apply hE0
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    apply lp.ext
    funext n
    exact h2 (n - k + 1).toNat x hx n (by omega)
  have h4 : ∀ k, N k ≤ E := fun k => hcon E (N k) hEc (hNc k) hET (hNT k) (h1 k)
  apply hE1
  rw [eq_top_iff]
  intro x _
  refine hEc.mem_of_tendsto (lp.hasSum_single hp x) (Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun j _ => h4 j ((hN j _).2 fun n hn => ?_)
  exact lp.single_apply_ne _ _ _ hn.ne

end furtherCorollaries

section locallyCompact
open scoped Pointwise
open MeasureTheory

/-! ## 11. Weil's lemma -/

section weil

/-- **Weil's lemma** on groups with one topological generator: in a locally compact Hausdorff group
every element `h` either lies in a compact subgroup, or `1` has a neighbourhood containing no power
`h ^ n`, `n ≠ 0` (so that `⟨h⟩` is infinite cyclic and discrete). -/
lemma weil_dichotomy {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (h : G) :
    (∃ K : Subgroup G, IsCompact (K : Set G) ∧ h ∈ K) ∨
      (∃ B ∈ 𝓝 (1 : G), ∀ n : ℤ, h ^ n ∈ B → n = 0) := by
  classical
  by_cases hfin : IsOfFinOrder h
  · left
    refine ⟨Subgroup.zpowers h, ?_, Subgroup.mem_zpowers h⟩
    have : Finite (Subgroup.zpowers h) := hfin.finite_zpowers
    exact (Set.toFinite _).isCompact
  have hinj : Function.Injective fun n : ℤ => h ^ n := injective_zpow_iff_not_isOfFinOrder.2 hfin
  by_contra hcon
  push Not at hcon
  obtain ⟨hcon1, hcon2⟩ := hcon
  -- powers with large exponents close to `1`
  have claim1 : ∀ B ∈ 𝓝 (1 : G), ∀ N : ℕ, ∃ n : ℤ, (N : ℤ) < n ∧ h ^ n ∈ B := by
    intro B hB N
    let S : Set G := (fun n : ℤ => h ^ n) '' {n : ℤ | n ≠ 0 ∧ |n| ≤ N}
    have hS : S.Finite := by
      refine Set.Finite.image _ ((Set.finite_Icc (-(N : ℤ)) N).subset ?_)
      rintro n ⟨_, hn⟩
      exact abs_le.1 hn
    have h1S : (1 : G) ∉ S := by
      rintro ⟨n, ⟨hn, _⟩, h1⟩
      refine hn (hinj ?_)
      show h ^ n = h ^ (0 : ℤ)
      rw [zpow_zero]
      exact h1
    have hBi : B⁻¹ ∈ 𝓝 (1 : G) := inv_mem_nhds_one G hB
    have hB' : (B ∩ B⁻¹) ∩ Sᶜ ∈ 𝓝 (1 : G) :=
      inter_mem (inter_mem hB hBi) (hS.isClosed.isOpen_compl.mem_nhds h1S)
    obtain ⟨n, hn, hn0⟩ := hcon2 _ hB'
    have hnN : (N : ℤ) < |n| := by
      by_contra hle
      push Not at hle
      exact hn.2 ⟨n, ⟨hn0, hle⟩, rfl⟩
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · refine ⟨-n, by rwa [abs_of_neg hneg] at hnN, ?_⟩
      have := hn.1.2
      rwa [Set.mem_inv, ← zpow_neg] at this
    · exact ⟨n, by rwa [abs_of_pos hpos] at hnN, hn.1.1⟩
  obtain ⟨V0, hV0c, hV0⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hVV0, hVo, h1V⟩ := mem_nhds_iff.1 hV0
  let K : Subgroup G := (Subgroup.zpowers h).topologicalClosure
  have hKcl : IsClosed (K : Set G) := Subgroup.isClosed_topologicalClosure _
  have hKz : ∀ m : ℤ, h ^ m ∈ K := fun m =>
    Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers h m)
  -- every point of the closure returns to `V` after a positive time
  have claim2 : ∀ x ∈ K, ∃ n : ℕ, h ^ ((n : ℤ) + 1) * x ∈ V := by
    intro x hx
    have hx' : x⁻¹ ∈ closure ((Subgroup.zpowers h : Subgroup G) : Set G) := by
      have := K.inv_mem hx
      rwa [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at this
    obtain ⟨_, hgV, ⟨m, rfl⟩⟩ := mem_closure_iff.1 hx' {g | g * x ∈ V}
      (hVo.preimage (continuous_mul_const x)) (by simpa using h1V)
    have h2 : {g | g * (h ^ m * x) ∈ V} ∈ 𝓝 (1 : G) :=
      (hVo.preimage (continuous_mul_const (h ^ m * x))).mem_nhds (by simpa using hgV)
    obtain ⟨n, hn, hnV⟩ := claim1 _ h2 m.natAbs
    refine ⟨(n + m - 1).toNat, ?_⟩
    have h3 : (((n + m - 1).toNat : ℕ) : ℤ) + 1 = n + m := by omega
    rw [h3, zpow_add, mul_assoc]
    exact hnV
  -- a uniform bound for the return time on the compact set `V0 ∩ K`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ V0 ∩ (K : Set G), ∃ n : ℕ, n < N ∧ h ^ ((n : ℤ) + 1) * x ∈ V := by
    obtain ⟨t, ht⟩ := (hV0c.inter_right hKcl).elim_finite_subcover
      (fun n : ℕ => {x | h ^ ((n : ℤ) + 1) * x ∈ V})
      (fun n => hVo.preimage (continuous_const_mul _))
      (fun x hx => by
        obtain ⟨n, hn⟩ := claim2 x hx.2
        exact Set.mem_iUnion.2 ⟨n, hn⟩)
    refine ⟨t.sup id + 1, fun x hx => ?_⟩
    obtain ⟨n, hnt, hn⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact ⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hnt), hn⟩
  -- every power of `h` was in `V` at most `N` steps ago
  have claim3 : ∀ m : ℤ, ∃ j : ℕ, j ≤ N ∧ h ^ (m - j) ∈ V := by
    intro m
    have hVi : V⁻¹ ∈ 𝓝 (1 : G) := inv_mem_nhds_one G (hVo.mem_nhds h1V)
    obtain ⟨t, ht, htV⟩ := claim1 _ hVi m.natAbs
    rw [Set.mem_inv, ← zpow_neg] at htV
    have ih : ∀ k : ℕ, ∃ j : ℕ, j ≤ N ∧ h ^ (-t + k - j) ∈ V := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _, by simpa using htV⟩
      | succ k ih =>
        obtain ⟨j, hj, hjV⟩ := ih
        rcases Nat.lt_or_ge j N with hjN | hjN
        · refine ⟨j + 1, hjN, ?_⟩
          have h3 : -t + ((k + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = -t + k - j := by push_cast; ring
          rw [h3]
          exact hjV
        · obtain ⟨n, hn, hnV⟩ := hN (h ^ (-t + k - j)) ⟨hVV0 hjV, hKz _⟩
          refine ⟨j - n, by omega, ?_⟩
          rw [← zpow_add] at hnV
          have h3 : -t + ((k + 1 : ℕ) : ℤ) - ((j - n : ℕ) : ℤ) = (n : ℤ) + 1 + (-t + k - j) := by
            omega
          rw [h3]
          exact hnV
    obtain ⟨j, hj, hjV⟩ := ih (m + t).toNat
    refine ⟨j, hj, ?_⟩
    have h3 : -t + (((m + t).toNat : ℕ) : ℤ) - j = m - j := by omega
    rwa [h3] at hjV
  -- hence `⟨h⟩` is relatively compact
  let L : Set G := ⋃ j ∈ Finset.range (N + 1), (fun x => h ^ (j : ℤ) * x) '' V0
  have hL : IsCompact L :=
    (Finset.range (N + 1)).isCompact_biUnion fun j _ => hV0c.image (continuous_const_mul _)
  have hzL : ((Subgroup.zpowers h : Subgroup G) : Set G) ⊆ L := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨j, hj, hjV⟩ := claim3 m
    refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (by omega), h ^ (m - j), hVV0 hjV, ?_⟩
    show h ^ (j : ℤ) * h ^ (m - j) = h ^ m
    rw [← zpow_add]
    congr 1
    ring
  have hKL : (K : Set G) ⊆ L := by
    rw [Subgroup.topologicalClosure_coe]
    exact closure_minimal hzL hL.isClosed
  refine hcon1 K (hL.of_isClosed_subset hKcl hKL) ?_
  have := hKz 1
  rwa [zpow_one] at this

end weil

/-! ## 12. The weighted space `L^p(G, w)` of a measure space -/

section weightedLp
variable {G : Type*} [MeasurableSpace G]

/-- The measure `w ^ p dμ`, so that `L^p(G, w) = L^p(G, w ^ p dμ)`,
`‖F‖ ^ p = ∫ |F| ^ p w ^ p dμ` (`1 ≤ p < ∞`). -/
def wMeasure (μ : Measure G) (w : G → ℝ) (p : ℝ≥0∞) : Measure G :=
  μ.withDensity fun x => ENNReal.ofReal (w x) ^ p.toReal

variable {μ : Measure G} {w : G → ℝ} {p : ℝ≥0∞}

lemma wMeasure_ac : wMeasure μ w p ≪ μ := withDensity_absolutelyContinuous _ _

lemma measurable_density (hwm : Measurable w) :
    Measurable fun x => ENNReal.ofReal (w x) ^ p.toReal :=
  hwm.ennreal_ofReal.pow_const _

lemma ac_wMeasure (hwm : Measurable w) (hw : ∀ x, 0 < w x) : μ ≪ wMeasure μ w p := by
  refine withDensity_absolutelyContinuous' (measurable_density hwm).aemeasurable ?_
  refine Eventually.of_forall fun x => ?_
  have h1 : ENNReal.ofReal (w x) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hw x
  exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 h1) ENNReal.ofReal_ne_top).ne'

/-- `L^p(G, w)` for a weight `w` and `1 ≤ p < ∞` -/
abbrev Scalar.WL (𝕜 : Type*) [RCLike 𝕜] (μ : Measure G) (w : G → ℝ) (p : ℝ≥0∞) :=
  MeasureTheory.Lp 𝕜 p (wMeasure μ w p)

/-- The complex weighted space. -/
abbrev WL (μ : Measure G) (w : G → ℝ) (p : ℝ≥0∞) := Scalar.WL ℂ μ w p

variable [hp1 : Fact (1 ≤ p)]

lemma toReal_pos' (hp : p ≠ ⊤) : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero hp

/-- on a set where `w ≥ c`, the measure `μ` is dominated by `c ^ (-p) w ^ p dμ` -/
lemma restrict_le (hp : p ≠ ⊤) {A : Set G} (hA : MeasurableSet A) {c : ℝ} (hc : 0 < c)
    (hcA : ∀ x ∈ A, c ≤ w x) :
    μ.restrict A ≤ (ENNReal.ofReal c ^ p.toReal)⁻¹ • wMeasure μ w p := by
  have hpr := toReal_pos' hp
  have hc1 : ENNReal.ofReal c ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc
  have hc2 : ENNReal.ofReal c ^ p.toReal ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc1) ENNReal.ofReal_ne_top).ne'
  have hc3 : ENNReal.ofReal c ^ p.toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hpr.le ENNReal.ofReal_ne_top
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.restrict_apply hS, smul_apply, smul_eq_mul, wMeasure, withDensity_apply _ hS]
  have h1 : ENNReal.ofReal c ^ p.toReal * μ (S ∩ A) ≤
      ∫⁻ x in S, ENNReal.ofReal (w x) ^ p.toReal ∂μ := by
    calc ENNReal.ofReal c ^ p.toReal * μ (S ∩ A)
        = ∫⁻ _ in S ∩ A, ENNReal.ofReal c ^ p.toReal ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in S ∩ A, ENNReal.ofReal (w x) ^ p.toReal ∂μ := by
          refine setLIntegral_mono' (hS.inter hA) fun x hx => ?_
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hcA x hx.2)) hpr.le
      _ ≤ _ := lintegral_mono_set Set.inter_subset_left
  calc μ (S ∩ A) = (ENNReal.ofReal c ^ p.toReal)⁻¹ * (ENNReal.ofReal c ^ p.toReal * μ (S ∩ A)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc2 hc3, one_mul]
    _ ≤ _ := by gcongr

/-- the bound for the functional `F ↦ ∫_A F dμ` on `L^p(G, w)` -/
lemma Scalar.setIntegral_bound {𝕜 : Type*} [RCLike 𝕜] (hp : p ≠ ⊤) (hwm : Measurable w) (hw : ∀ x, 0 < w x)
    {A : Set G} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤) {c : ℝ} (hc : 0 < c)
    (hcA : ∀ x ∈ A, c ≤ w x) (F : Scalar.WL 𝕜 μ w p) :
    IntegrableOn F A μ ∧
      ‖∫ x in A, F x ∂μ‖ ≤ c⁻¹ * μ.real A ^ (1 - 1 / p.toReal) * ‖F‖ := by
  have hpr := toReal_pos' hp
  have hF := MeasureTheory.Lp.memLp F
  have hFm : AEStronglyMeasurable F μ := hF.aestronglyMeasurable.mono_ac (ac_wMeasure hwm hw)
  have hc1 : ENNReal.ofReal c ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc
  have h1 : eLpNorm F p (μ.restrict A) ≤ (ENNReal.ofReal c)⁻¹ * eLpNorm F p (wMeasure μ w p) := by
    refine (eLpNorm_mono_measure _ (restrict_le hp hA hc hcA)).trans ?_
    rw [eLpNorm_smul_measure_of_ne_top hp _ _ hF.aestronglyMeasurable, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) zero_le
    rw [← ENNReal.inv_rpow, ← ENNReal.rpow_mul]
    have h2 : p.toReal * (1 / p).toReal = 1 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one]
      field_simp
    rw [h2, ENNReal.rpow_one]
  have h2 : eLpNorm F 1 (μ.restrict A) ≤
      (ENNReal.ofReal c)⁻¹ * eLpNorm F p (wMeasure μ w p) * μ A ^ (1 - 1 / p.toReal) := by
    have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict A) hp1.out hFm.restrict
    rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right h1 zero_le)
  have he : 0 ≤ 1 - 1 / p.toReal := by
    have h3 : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hp hp1.out
      simpa using this
    rw [sub_nonneg, div_le_one hpr]
    exact h3
  have hfin : (ENNReal.ofReal c)⁻¹ * eLpNorm F p (wMeasure μ w p) * μ A ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc1) hF.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg he hμA)
  have hint : IntegrableOn F A μ := by
    rw [IntegrableOn, ← memLp_one_iff_integrable]
    exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (lt_of_le_of_lt h2 hfin.lt_top)
  refine ⟨hint, ?_⟩
  have h4 : ‖∫ x in A, F x ∂μ‖ₑ ≤ eLpNorm F 1 (μ.restrict A) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hFm.restrict]
    exact eNorm_integral_le_lintegral_eNorm _
  have h5 := ENNReal.toReal_mono hfin (h4.trans h2)
  rw [toReal_eNorm] at h5
  refine h5.trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc.le,
    ← ENNReal.toReal_rpow, MeasureTheory.Lp.norm_def]
  simp only [Measure.real]
  ring

lemma setIntegral_bound (hp : p ≠ ⊤) (hwm : Measurable w) (hw : ∀ x, 0 < w x)
    {A : Set G} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤) {c : ℝ} (hc : 0 < c)
    (hcA : ∀ x ∈ A, c ≤ w x) (F : WL μ w p) :
    IntegrableOn F A μ ∧
      ‖∫ x in A, F x ∂μ‖ ≤ c⁻¹ * μ.real A ^ (1 - 1 / p.toReal) * ‖F‖ :=
  Scalar.setIntegral_bound (𝕜 := ℂ) hp hwm hw hA hμA hc hcA F

end weightedLp

/-! ## 13. Set functionals, indicator functions, and right translation of Haar measure -/

section functionals
variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {w : G → ℝ} {p : ℝ≥0∞}
  [hp1 : Fact (1 ≤ p)]

/-- The functional `F ↦ ∫_A F dμ` on `L^p(G, w)`, for a set `A` of finite measure on which `w` is
bounded below. -/
lemma Scalar.exists_setInt {𝕜 : Type*} [RCLike 𝕜] (hp : p ≠ ⊤) (hwm : Measurable w) (hw : ∀ x, 0 < w x)
    {A : Set G} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤) {c : ℝ} (hc : 0 < c)
    (hcA : ∀ x ∈ A, c ≤ w x) :
    ∃ φ : Scalar.WL 𝕜 μ w p →L[𝕜] 𝕜, (∀ F, φ F = ∫ x in A, F x ∂μ) ∧
      ‖φ‖ ≤ c⁻¹ * μ.real A ^ (1 - 1 / p.toReal) := by
  have hb := fun F : Scalar.WL 𝕜 μ w p => Scalar.setIntegral_bound (𝕜 := 𝕜) hp hwm hw hA hμA hc hcA F
  have hac : μ.restrict A ≪ wMeasure μ w p :=
    Measure.restrict_le_self.absolutelyContinuous.trans (ac_wMeasure hwm hw)
  let L : Scalar.WL 𝕜 μ w p →ₗ[𝕜] 𝕜 :=
    { toFun := fun F => ∫ x in A, F x ∂μ
      map_add' := by
        intro F F'
        rw [← integral_add (hb F).1 (hb F').1]
        exact integral_congr_ae (hac.ae_le (MeasureTheory.Lp.coeFn_add F F'))
      map_smul' := by
        intro z F
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (hac.ae_le (MeasureTheory.Lp.coeFn_smul z F)) }
  have hK : 0 ≤ c⁻¹ * μ.real A ^ (1 - 1 / p.toReal) := by
    have : 0 ≤ μ.real A := measureReal_nonneg
    positivity
  exact ⟨L.mkContinuous _ fun F => (hb F).2, fun F => rfl, L.mkContinuous_norm_le hK _⟩

lemma exists_setInt (hp : p ≠ ⊤) (hwm : Measurable w) (hw : ∀ x, 0 < w x)
    {A : Set G} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤) {c : ℝ} (hc : 0 < c)
    (hcA : ∀ x ∈ A, c ≤ w x) :
    ∃ φ : WL μ w p →L[ℂ] ℂ, (∀ F, φ F = ∫ x in A, F x ∂μ) ∧
      ‖φ‖ ≤ c⁻¹ * μ.real A ^ (1 - 1 / p.toReal) :=
  Scalar.exists_setInt (𝕜 := ℂ) hp hwm hw hA hμA hc hcA

/-- The indicator of a set `B` of finite measure on which `w` is bounded, as an element of
`L^p(G, w)`. -/
lemma Scalar.exists_indicator {𝕜 : Type*} [RCLike 𝕜] (hp : p ≠ ⊤) (hwm : Measurable w) (hw : ∀ x, 0 < w x)
    {B : Set G} (hB : MeasurableSet B) (hμB : μ B ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hCB : ∀ x ∈ B, w x ≤ C) :
    ∃ E : Scalar.WL 𝕜 μ w p, (E =ᵐ[μ] B.indicator fun _ => (1 : 𝕜)) ∧
      ‖E‖ ≤ C * μ.real B ^ (1 / p.toReal) := by
  have hpr := toReal_pos' hp
  have h1 : wMeasure μ w p B ≤ ENNReal.ofReal C ^ p.toReal * μ B := by
    rw [wMeasure, withDensity_apply _ hB, ← setLIntegral_const]
    refine setLIntegral_mono' hB fun x hx => ?_
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hCB x hx)) hpr.le
  have h2 : ENNReal.ofReal C ^ p.toReal * μ B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpr.le ENNReal.ofReal_ne_top) hμB
  have h3 : wMeasure μ w p B ≠ ⊤ := ne_top_of_le_ne_top h2 h1
  refine ⟨indicatorConstLp p hB h3 (1 : 𝕜),
    (ac_wMeasure hwm hw).ae_le indicatorConstLp_coeFn, ?_⟩
  rw [norm_indicatorConstLp p_ne_zero hp, norm_one, one_mul]
  have h4 : (wMeasure μ w p).real B ≤ C ^ p.toReal * μ.real B := by
    have h5 := ENNReal.toReal_mono h2 h1
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC] at h5
    exact h5
  calc (wMeasure μ w p).real B ^ (1 / p.toReal) ≤ (C ^ p.toReal * μ.real B) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow measureReal_nonneg h4 (by positivity)
    _ = C * μ.real B ^ (1 / p.toReal) := by
        rw [Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_mul hC,
          mul_one_div_cancel hpr.ne', Real.rpow_one]

lemma exists_indicator (hp : p ≠ ⊤) (hwm : Measurable w) (hw : ∀ x, 0 < w x)
    {B : Set G} (hB : MeasurableSet B) (hμB : μ B ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hCB : ∀ x ∈ B, w x ≤ C) :
    ∃ E : WL μ w p, (E =ᵐ[μ] B.indicator fun _ => (1 : ℂ)) ∧
      ‖E‖ ≤ C * μ.real B ^ (1 / p.toReal) :=
  Scalar.exists_indicator (𝕜 := ℂ) hp hwm hw hB hμB hC hCB

/-- `∫_A 1_B dμ = μ (A ∩ B)` -/
lemma Scalar.setInt_indicator {𝕜 : Type*} [RCLike 𝕜] {A B : Set G} (hB : MeasurableSet B) {E : G → 𝕜}
    (hE : E =ᵐ[μ] B.indicator fun _ => (1 : 𝕜)) :
    ∫ x in A, E x ∂μ = (μ.real (A ∩ B) : 𝕜) := by
  rw [integral_congr_ae (ae_restrict_of_ae hE), setIntegral_indicator hB, setIntegral_const]
  rw [RCLike.real_smul_eq_coe_mul, mul_one]

lemma setInt_indicator {A B : Set G} (hB : MeasurableSet B) {E : G → ℂ}
    (hE : E =ᵐ[μ] B.indicator fun _ => (1 : ℂ)) :
    ∫ x in A, E x ∂μ = (μ.real (A ∩ B) : ℂ) :=
  Scalar.setInt_indicator (𝕜 := ℂ) hB hE

end functionals

section groupmeasure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- left translation: `∫_A F (s⁻¹ x) dμ = ∫_{s⁻¹ A} F dμ` -/
lemma Scalar.setInt_translate {𝕜 : Type*} [RCLike 𝕜] (μ : Measure G) [μ.IsMulLeftInvariant] {F F' : G → 𝕜} (s : G)
    (hF : F' =ᵐ[μ] fun x => F (s⁻¹ * x)) (A : Set G) :
    ∫ x in A, F' x ∂μ = ∫ x in (fun x => s * x) ⁻¹' A, F x ∂μ := by
  rw [integral_congr_ae (ae_restrict_of_ae hF),
    ← (measurePreserving_mul_left μ s).setIntegral_preimage_emb (measurableEmbedding_mulLeft s)]
  simp only [inv_mul_cancel_left]

lemma setInt_translate (μ : Measure G) [μ.IsMulLeftInvariant] {F F' : G → ℂ} (s : G)
    (hF : F' =ᵐ[μ] fun x => F (s⁻¹ * x)) (A : Set G) :
    ∫ x in A, F' x ∂μ = ∫ x in (fun x => s * x) ⁻¹' A, F x ∂μ :=
  Scalar.setInt_translate (𝕜 := ℂ) μ s hF A

/-- right translation multiplies Haar measure by a positive constant, multiplicatively in the
translation -/
lemma exists_modulus [LocallyCompactSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (h : G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℤ) (A : Set G), MeasurableSet A →
      μ.real ((fun x => x * h ^ n) ⁻¹' A) = δ ^ n * μ.real A ∧
        (μ A ≠ ⊤ → μ ((fun x => x * h ^ n) ⁻¹' A) ≠ ⊤) := by
  have hmap : ∀ g : G, Measure.map (fun x => x * g) μ = Measure.modularCharacterFun g • μ := by
    intro g
    have : (Measure.map (fun x => x * g) μ).Regular :=
      Measure.Regular.map (μ := μ) (Homeomorph.mulRight g)
    rw [Measure.modularCharacterFun_eq_haarScalarFactor μ g]
    exact Measure.isMulLeftInvariant_eq_smul_of_regular _ μ
  have hpos : (0 : ℝ) < Measure.modularCharacterFun h := by
    exact_mod_cast Measure.modularCharacterFun_pos h
  have hpow : ∀ n : ℤ, (Measure.modularCharacterFun (h ^ n) : ℝ) =
      (Measure.modularCharacterFun h : ℝ) ^ n := by
    intro n
    have h1 : Measure.modularCharacterFun (h ^ n) = Measure.modularCharacterFun h ^ n :=
      map_zpow Measure.modularCharacter h n
    rw [h1, NNReal.coe_zpow]
  refine ⟨Measure.modularCharacterFun h, hpos, fun n A hA => ?_⟩
  have h1 : μ ((fun x => x * h ^ n) ⁻¹' A) = Measure.modularCharacterFun (h ^ n) • μ A := by
    rw [← Measure.map_apply (measurable_mul_const _) hA, hmap]
    rfl
  constructor
  · rw [Measure.real, h1, ← hpow]
    simp [Measure.real, ENNReal.smul_def]
  · intro h2
    rw [h1, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top h2

end groupmeasure

/-! ## 14. Theorem 5, case (i): a nontrivial compact subgroup -/

section lcg_compact
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Theorem 5, case (i): some `h ≠ 1` lies in a compact subgroup. -/
lemma Scalar.lcg_case_compact {𝕜 : Type*} [RCLike 𝕜] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (p : ℝ≥0∞)
    [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x) (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (h : G) (hh : h ≠ 1) (K : Subgroup G) (hK : IsCompact (K : Set G)) (hhK : h ∈ K) :
    ∃ M : Submodule 𝕜 (Scalar.WL 𝕜 μ w p), IsClosed (M : Set (Scalar.WL 𝕜 μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : G, ∀ F' : Scalar.WL 𝕜 μ w p, (F' =ᵐ[μ] fun x => F (s⁻¹ * x)) → F' ∈ M := by
  classical
  -- relatively compact measurable sets
  let J : Type _ := {A : Set G // MeasurableSet A ∧ ∃ C, IsCompact C ∧ A ⊆ C}
  have hJ : ∀ A : J, μ A.1 ≠ ⊤ := by
    rintro ⟨A, hA, C, hC, hAC⟩
    exact ((measure_mono hAC).trans_lt hC.measure_lt_top).ne
  have hφ : ∀ A : J, ∃ φ : Scalar.WL 𝕜 μ w p →L[𝕜] 𝕜, ∀ F, φ F = ∫ x in A.1, F x ∂μ := by
    rintro ⟨A, hA, C, hC, hAC⟩
    obtain ⟨c, C', hc, hcC⟩ := hwK C hC
    obtain ⟨φ, hφ, _⟩ := Scalar.exists_setInt (𝕜 := 𝕜) (μ := μ) (p := p) hp hwm hw hA (hJ ⟨A, hA, C, hC, hAC⟩) hc
      fun x hx => (hcC x (hAC hx)).1
    exact ⟨φ, hφ⟩
  choose φ hφ using hφ
  let R : J → J := fun A => ⟨(fun x => x * h) ⁻¹' A.1, measurable_mul_const h A.2.1, by
    obtain ⟨C, hC, hAC⟩ := A.2.2
    exact ⟨_, (Homeomorph.mulRight h).isCompact_preimage.2 hC, Set.preimage_mono hAC⟩⟩
  let L : G → J → J := fun s A => ⟨(fun x => s * x) ⁻¹' A.1, measurable_const_mul s A.2.1, by
    obtain ⟨C, hC, hAC⟩ := A.2.2
    exact ⟨_, (Homeomorph.mulLeft s).isCompact_preimage.2 hC, Set.preimage_mono hAC⟩⟩
  -- indicator functions
  have hE : ∀ A : J, ∃ E : Scalar.WL 𝕜 μ w p, E =ᵐ[μ] A.1.indicator fun _ => (1 : 𝕜) := by
    rintro ⟨A, hA, C, hC, hAC⟩
    obtain ⟨c, C', hc, hcC⟩ := hwK C hC
    obtain ⟨E, hE, _⟩ := Scalar.exists_indicator (𝕜 := 𝕜) (μ := μ) (p := p) hp hwm hw hA
      (hJ ⟨A, hA, C, hC, hAC⟩) (le_max_right C' 0)
      fun x hx => ((hcC x (hAC hx)).2).trans (le_max_left _ _)
    exact ⟨E, hE⟩
  choose E hE using hE
  have hφE : ∀ A B : J, φ A (E B) = (μ.real (A.1 ∩ B.1) : 𝕜) := fun A B => by
    rw [hφ, Scalar.setInt_indicator (𝕜 := 𝕜) B.2.1 (hE B)]
  let M : Submodule 𝕜 (Scalar.WL 𝕜 μ w p) :=
    ⨅ A : J, LinearMap.ker (φ (R A) - φ A : Scalar.WL 𝕜 μ w p →ₗ[𝕜] 𝕜)
  have hM : ∀ F, F ∈ M ↔ ∀ A : J, φ (R A) F = φ A F := by
    intro F
    simp only [M, Submodule.mem_iInf, LinearMap.mem_ker]
    refine forall_congr' fun A => ?_
    rw [LinearMap.sub_apply, sub_eq_zero]
    rfl
  obtain ⟨V0, hV0c, hV0⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hVV0, hVo, h1V⟩ := mem_nhds_iff.1 hV0
  refine ⟨M, Scalar.isClosed_iInf_ker (𝕜 := 𝕜) fun A => φ (R A) - φ A, ?_, ?_, ?_⟩
  · -- the indicator function of `V K`
    let Ω : J := ⟨V * (K : Set G), (hVo.mul_right).measurableSet, V0 * (K : Set G), hV0c.mul hK,
      Set.mul_subset_mul_right hVV0⟩
    have hΩh : (fun x => x * h) ⁻¹' Ω.1 = Ω.1 := by
      ext x
      constructor
      · rintro ⟨v, hv, k, hk, hvk⟩
        refine ⟨v, hv, k * h⁻¹, K.mul_mem hk (K.inv_mem hhK), ?_⟩
        show v * (k * h⁻¹) = x
        have hvk' : v * k = x * h := hvk
        rw [← mul_assoc, hvk', mul_inv_cancel_right]
      · rintro ⟨v, hv, k, hk, rfl⟩
        exact ⟨v, hv, k * h, K.mul_mem hk hhK, (mul_assoc _ _ _).symm⟩
    have hΩpos : 0 < μ.real Ω.1 := by
      refine ENNReal.toReal_pos (IsOpen.measure_pos μ hVo.mul_right ?_).ne' (hJ Ω)
      exact ⟨1 * 1, Set.mul_mem_mul h1V K.one_mem⟩
    obtain ⟨δ, hδ, hδA⟩ := exists_modulus μ h
    have hδ1 : δ = 1 := by
      have h1 := (hδA 1 Ω.1 Ω.2.1).1
      simp only [zpow_one] at h1
      rw [hΩh] at h1
      exact (mul_right_cancel₀ hΩpos.ne' ((one_mul _).trans h1)).symm
    have hEΩ : E Ω ∈ M := by
      rw [hM]
      intro A
      rw [hφE, hφE]
      have h1 : (R A).1 ∩ Ω.1 = (fun x => x * h) ⁻¹' (A.1 ∩ Ω.1) := by
        rw [Set.preimage_inter, hΩh]
      have h2 := (hδA 1 (A.1 ∩ Ω.1) (A.2.1.inter Ω.2.1)).1
      simp only [zpow_one, hδ1, one_mul] at h2
      rw [h1, h2]
    intro hbot
    rw [hbot, Submodule.mem_bot] at hEΩ
    have h3 := hφE Ω Ω
    rw [hEΩ, map_zero, Set.inter_self] at h3
    have h4 : μ.real Ω.1 = 0 := RCLike.ofReal_eq_zero.mp h3.symm
    exact hΩpos.ne' h4
  · -- a small set which is moved off itself
    obtain ⟨P, Q, hP, hQ, h1P, hhQ, hPQ⟩ := t2_separation hh.symm
    let U : J := ⟨V ∩ P ∩ (fun x => x * h) ⁻¹' Q,
      ((hVo.inter hP).inter (hQ.preimage (continuous_mul_const h))).measurableSet, V0, hV0c,
      fun x hx => hVV0 hx.1.1⟩
    have hUpos : 0 < μ.real U.1 := by
      refine ENNReal.toReal_pos (IsOpen.measure_pos μ
        ((hVo.inter hP).inter (hQ.preimage (continuous_mul_const h)))
        ⟨1, ⟨h1V, h1P⟩, ?_⟩).ne' (hJ U)
      show 1 * h ∈ Q
      rwa [one_mul]
    intro htop
    have h1 : E U ∈ M := by rw [htop]; exact Submodule.mem_top
    have h2 := (hM _).1 h1 U
    rw [hφE, hφE, Set.inter_self] at h2
    have h3 : (R U).1 ∩ U.1 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨h4, h5⟩
      exact Set.disjoint_left.1 hPQ h4.1.2 h5.2
    rw [h3, measureReal_empty] at h2
    have h4 : (0 : ℝ) = μ.real U.1 := RCLike.ofReal_inj.mp h2
    exact hUpos.ne h4
  · intro F hF s F' hF'
    rw [hM] at hF ⊢
    intro A
    have h1 : ∀ B : J, φ B F' = φ (L s B) F := fun B => by
      rw [hφ, hφ, Scalar.setInt_translate (𝕜 := 𝕜) μ s hF']
    have h2 : L s (R A) = R (L s A) := by
      apply Subtype.ext
      ext x
      show s * x * h ∈ A.1 ↔ s * (x * h) ∈ A.1
      rw [mul_assoc]
    rw [h1, h1, h2, hF]

lemma lcg_case_compact (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (p : ℝ≥0∞)
    [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x) (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (h : G) (hh : h ≠ 1) (K : Subgroup G) (hK : IsCompact (K : Set G)) (hhK : h ∈ K) :
    ∃ M : Submodule ℂ (WL μ w p), IsClosed (M : Set (WL μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : G, ∀ F' : WL μ w p, (F' =ᵐ[μ] fun x => F (s⁻¹ * x)) → F' ∈ M :=
  Scalar.lcg_case_compact (𝕜 := ℂ) μ p hp w hw hwm hwK h hh K hK hhK

end lcg_compact

/-! ## 15. The set `U` of Theorem 5, case (ii) -/

section lcg_discrete
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- The set `U` of the text: positive finite measure, `U h ^ n` pairwise disjoint, and
`N⁻¹ w (h ^ n) ≤ w (u h ^ n) ≤ N w (h ^ n)` for `u ∈ U`, `n ∈ ℤ`. -/
lemma exists_good_set (μ : Measure G) [μ.IsHaarMeasure] (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w) (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x)
    (h : G) (B : Set G) (hB : B ∈ 𝓝 (1 : G)) (hBh : ∀ n : ℤ, h ^ n ∈ B → n = 0) :
    ∃ (U : Set G) (N : ℝ), 0 < N ∧ MeasurableSet U ∧ μ U ≠ ⊤ ∧ μ U ≠ 0 ∧
      (∀ u ∈ U, ∀ n : ℤ, w (u * h ^ n) ≤ N * w (h ^ n) ∧ w (h ^ n) ≤ N * w (u * h ^ n)) ∧
      ∀ u ∈ U, ∀ u' ∈ U, ∀ n k : ℤ, u * h ^ n = u' * h ^ k → n = k := by
  obtain ⟨V0, hV0c, hV0⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V', hV', hV'B⟩ := exists_nhds_split_inv hB
  let B0 : Set G := interior (V0 ∩ V'⁻¹)
  have hB0o : IsOpen B0 := isOpen_interior
  have h1B0 : (1 : G) ∈ B0 := by
    rw [mem_interior_iff_mem_nhds]
    exact inter_mem hV0 (inv_mem_nhds_one G hV')
  have hB0 : B0 ⊆ V0 ∩ V'⁻¹ := interior_subset
  let U : ℕ → Set G := fun N => B0 ∩ ⋂ n : ℤ,
    ({u | w (u * h ^ n) ≤ N * w (h ^ n)} ∩ {u | w (h ^ n) ≤ N * w (u * h ^ n)})
  have hcov : B0 ⊆ ⋃ N, U N := by
    intro u hu
    obtain ⟨C1, hC1⟩ := hW u
    obtain ⟨C2, hC2⟩ := hW u⁻¹
    obtain ⟨N, hN⟩ := exists_nat_ge (max C1 C2)
    refine Set.mem_iUnion.2 ⟨N, hu, Set.mem_iInter.2 fun n => ⟨?_, ?_⟩⟩
    · exact (hC1 _).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hN) (hw _).le)
    · have h1 := hC2 (u * h ^ n)
      rw [inv_mul_cancel_left] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hN) (hw _).le)
  obtain ⟨N, hN⟩ : ∃ N, μ (U N) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : μ (⋃ N, U N) = 0 := measure_iUnion_null hcon
    have h2 : μ B0 = 0 := measure_mono_null hcov h1
    exact (hB0o.measure_pos μ ⟨1, h1B0⟩).ne' h2
  have hUm : MeasurableSet (U N) := by
    refine hB0o.measurableSet.inter (MeasurableSet.iInter fun n => ?_)
    have h1 : Measurable fun u : G => w (u * h ^ n) := hwm.comp (measurable_mul_const _)
    exact (measurableSet_le h1 measurable_const).inter
      (measurableSet_le measurable_const (h1.const_mul _))
  have hUw : ∀ u ∈ U N, ∀ n : ℤ,
      w (u * h ^ n) ≤ N * w (h ^ n) ∧ w (h ^ n) ≤ N * w (u * h ^ n) :=
    fun u hu n => Set.mem_iInter.1 hu.2 n
  have hNpos : (0 : ℝ) < N := by
    obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hN
    have h1 := (hUw u hu 0).1
    have h2 := hw (u * h ^ (0 : ℤ))
    have h3 := hw (h ^ (0 : ℤ))
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨U N, N, hNpos, hUm, ?_, hN, hUw, ?_⟩
  · have h1 : U N ⊆ V0 := fun u hu => (hB0 hu.1).1
    exact ((measure_mono h1).trans_lt hV0c.measure_lt_top).ne
  · intro u hu u' hu' n k hnk
    have h1 : u'⁻¹ / u⁻¹ ∈ B := hV'B _ (hB0 hu'.1).2 _ (hB0 hu.1).2
    have h2 : u'⁻¹ / u⁻¹ = h ^ (k - n) := by
      rw [div_inv_eq_mul, zpow_sub, eq_mul_inv_iff_mul_eq, mul_assoc, hnk, inv_mul_cancel_left]
    rw [h2] at h1
    have h3 := hBh _ h1
    omega

end lcg_discrete

/-! ## 16. Theorem 5, case (ii), and the full theorem -/

/-- the weight `v n = (η ^ n) ^ r * w' n` has bounded ratios if `w'` has -/
lemma ratio_twist {η : ℝ} (hη : 0 < η) (r : ℝ) (w' : ℤ → ℝ) (hw' : ∀ n, 0 < w' n) (C1 C2 : ℝ)
    (h1 : ∀ n, w' (n + 1) ≤ C1 * w' n) (h2 : ∀ n, w' n ≤ C2 * w' (n + 1)) :
    ∃ C : ℝ, (∀ n : ℤ, (η ^ (n + 1)) ^ r * w' (n + 1) ≤ C * ((η ^ n) ^ r * w' n)) ∧
      ∀ n : ℤ, (η ^ n) ^ r * w' n ≤ C * ((η ^ (n + 1)) ^ r * w' (n + 1)) := by
  have hηn : ∀ n : ℤ, 0 < η ^ n := fun n => zpow_pos hη n
  have hηr : ∀ n : ℤ, 0 < (η ^ n) ^ r := fun n => Real.rpow_pos_of_pos (hηn n) _
  have h3 : ∀ n : ℤ, (η ^ (n + 1)) ^ r = (η ^ n) ^ r * η ^ r := fun n => by
    rw [zpow_add_one₀ hη.ne', Real.mul_rpow (hηn n).le hη.le]
  have h4 : 0 < η ^ r := Real.rpow_pos_of_pos hη _
  refine ⟨max (η ^ r * C1) ((η ^ r)⁻¹ * C2), fun n => ?_, fun n => ?_⟩
  · have h5 := hηr n
    have h6 : 0 < (η ^ n) ^ r * w' n := mul_pos h5 (hw' n)
    calc (η ^ (n + 1)) ^ r * w' (n + 1) ≤ (η ^ n) ^ r * η ^ r * (C1 * w' n) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_left (h1 n) (mul_pos h5 h4).le
      _ = (η ^ r * C1) * ((η ^ n) ^ r * w' n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h6.le
  · have h5 := hηr n
    have h6 : 0 < (η ^ (n + 1)) ^ r * w' (n + 1) := mul_pos (hηr _) (hw' _)
    calc (η ^ n) ^ r * w' n ≤ (η ^ n) ^ r * (C2 * w' (n + 1)) :=
          mul_le_mul_of_nonneg_left (h2 n) h5.le
      _ = ((η ^ r)⁻¹ * C2) * ((η ^ (n + 1)) ^ r * w' (n + 1)) := by
          rw [h3]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h6.le

section lcg_discrete2
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- Theorem 5, case (ii): `h` generates a discrete infinite cyclic subgroup. -/
lemma Scalar.lcg_case_discrete {𝕜 : Type*} [RCLike 𝕜] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (p : ℝ≥0∞)
    [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x) (hwm : Measurable w)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x)
    (h : G) (B : Set G) (hB : B ∈ 𝓝 (1 : G)) (hBh : ∀ n : ℤ, h ^ n ∈ B → n = 0) :
    ∃ M : Submodule 𝕜 (Scalar.WL 𝕜 μ w p), IsClosed (M : Set (Scalar.WL 𝕜 μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : G, ∀ F' : Scalar.WL 𝕜 μ w p, (F' =ᵐ[μ] fun x => F (s⁻¹ * x)) → F' ∈ M := by
  classical
  have hpr := toReal_pos' hp
  obtain ⟨U, N, hN, hUm, hUtop, hU0, hUw, hUd⟩ := exists_good_set μ w hw hwm hW h B hB hBh
  have hm : 0 < μ.real U := ENNReal.toReal_pos hU0 hUtop
  obtain ⟨η, hη, hηA⟩ := exists_modulus μ h⁻¹
  choose Cs hCs using hW
  have hCpos : ∀ s, 0 < Cs s := by
    intro s
    have h1 := hCs s 1
    have h2 := hw (s * 1)
    have h3 := hw 1
    by_contra hcon
    push Not at hcon
    nlinarith
  -- the sets `U h ^ n` and `s⁻¹ U h ^ k`
  let T : ℤ → Set G := fun n => (fun x => x * h⁻¹ ^ n) ⁻¹' U
  let A : G → ℤ → Set G := fun s k => (fun x => s * x) ⁻¹' T k
  have hTm : ∀ n, MeasurableSet (T n) := fun n => measurable_mul_const _ hUm
  have hAm : ∀ s k, MeasurableSet (A s k) := fun s k => measurable_const_mul _ (hTm k)
  have hTμ : ∀ n, μ.real (T n) = η ^ n * μ.real U := fun n => (hηA n U hUm).1
  have hTtop : ∀ n, μ (T n) ≠ ⊤ := fun n => (hηA n U hUm).2 hUtop
  have hAμ' : ∀ s k, μ (A s k) = μ (T k) := fun s k => measure_preimage_mul μ s (T k)
  have hAμ : ∀ s k, μ.real (A s k) = η ^ k * μ.real U := fun s k => by
    rw [← hTμ, Measure.real, hAμ']
    rfl
  have hA1 : ∀ k, A 1 k = T k := by
    intro k
    ext x
    show 1 * x ∈ T k ↔ x ∈ T k
    rw [one_mul]
  have hxT : ∀ n x, x ∈ T n → ∃ u ∈ U, x = u * h ^ n := fun n x hx =>
    ⟨x * h⁻¹ ^ n, hx, by rw [inv_zpow, inv_mul_cancel_right]⟩
  have hTd : ∀ n k, n ≠ k → T n ∩ T k = ∅ := by
    intro n k hnk
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨h1, h2⟩
    obtain ⟨u, hu, hux⟩ := hxT n x h1
    obtain ⟨u', hu', hux'⟩ := hxT k x h2
    exact hnk (hUd u hu u' hu' n k (hux.symm.trans hux'))
  -- the weight on these sets
  have hwT : ∀ n, ∀ x ∈ T n, w x ≤ N * w (h ^ n) := by
    intro n x hx
    obtain ⟨u, hu, rfl⟩ := hxT n x hx
    exact (hUw u hu n).1
  have hwA : ∀ s k, ∀ x ∈ A s k, (N * Cs s)⁻¹ * w (h ^ k) ≤ w x := by
    intro s k x hx
    obtain ⟨u, hu, hux⟩ := hxT k (s * x) hx
    have h1 := (hUw u hu k).2
    rw [← hux] at h1
    have h2 := hCs s x
    rw [inv_mul_le_iff₀ (mul_pos hN (hCpos s))]
    calc w (h ^ k) ≤ N * w (s * x) := h1
      _ ≤ N * (Cs s * w x) := mul_le_mul_of_nonneg_left h2 hN.le
      _ = _ := by ring
  -- functionals and indicators
  have hφ : ∀ s k, ∃ φ : Scalar.WL 𝕜 μ w p →L[𝕜] 𝕜, (∀ F, φ F = ∫ x in A s k, F x ∂μ) ∧
      ‖φ‖ ≤ ((N * Cs s)⁻¹ * w (h ^ k))⁻¹ * μ.real (A s k) ^ (1 - 1 / p.toReal) := fun s k =>
    Scalar.exists_setInt (𝕜 := 𝕜) hp hwm hw (hAm s k) (by rw [hAμ']; exact hTtop k)
      (mul_pos (inv_pos.2 (mul_pos hN (hCpos s))) (hw _)) (hwA s k)
  choose φ hφ hφn using hφ
  have hE : ∀ n, ∃ E : Scalar.WL 𝕜 μ w p, (E =ᵐ[μ] (T n).indicator fun _ => (1 : 𝕜)) ∧
      ‖E‖ ≤ N * w (h ^ n) * μ.real (T n) ^ (1 / p.toReal) := fun n =>
    Scalar.exists_indicator (𝕜 := 𝕜) hp hwm hw (hTm n) (hTtop n) (mul_nonneg hN.le (hw _).le) (hwT n)
  choose E hE hEn using hE
  have hφE : ∀ s k n, φ s k (E n) = (μ.real (A s k ∩ T n) : 𝕜) := fun s k n => by
    rw [hφ, Scalar.setInt_indicator (𝕜 := 𝕜) (hTm n) (hE n)]
  -- the Toeplitz structure
  have hToep : ∀ s n m, μ.real (A s (n + m) ∩ T n) = η ^ n * μ.real (A s m ∩ U) := by
    intro s n m
    have h1 : A s (n + m) ∩ T n = (fun x => x * h⁻¹ ^ n) ⁻¹' (A s m ∩ U) := by
      ext x
      show (s * x * h⁻¹ ^ (n + m) ∈ U ∧ x * h⁻¹ ^ n ∈ U) ↔
        (s * (x * h⁻¹ ^ n) * h⁻¹ ^ m ∈ U ∧ x * h⁻¹ ^ n ∈ U)
      rw [zpow_add, ← mul_assoc, ← mul_assoc]
    rw [h1]
    exact (hηA n _ ((hAm s m).inter hUm)).1
  have hT0 : T 0 = U := by
    ext x
    show x * h⁻¹ ^ (0 : ℤ) ∈ U ↔ x ∈ U
    rw [zpow_zero, mul_one]
  -- the weight on `ℤ`
  have hηn : ∀ n : ℤ, 0 < η ^ n := fun n => zpow_pos hη n
  have hηr : ∀ n : ℤ, 0 < (η ^ n) ^ (1 / p.toReal) := fun n => Real.rpow_pos_of_pos (hηn n) _
  obtain ⟨C, hv1, hv2⟩ := ratio_twist hη (1 / p.toReal) (fun n : ℤ => w (h ^ n)) (fun n => hw _)
    (Cs h) (Cs h⁻¹)
    (fun n => by
      have h3 := hCs h (h ^ n)
      rwa [← zpow_one_add, add_comm] at h3)
    (fun n => by
      have h3 := hCs h⁻¹ (h ^ (n + 1))
      rwa [add_comm, zpow_one_add, inv_mul_cancel_left, ← zpow_one_add, add_comm] at h3)
  have hEn' : ∀ n, ‖E n‖ ≤
      (N * μ.real U ^ (1 / p.toReal)) * ((η ^ n) ^ (1 / p.toReal) * w (h ^ n)) := by
    intro n
    refine (hEn n).trans (le_of_eq ?_)
    rw [hTμ, Real.mul_rpow (hηn n).le hm.le]
    ring
  have hφn' : ∀ s k, ‖φ s k‖ ≤ (N * Cs s * μ.real U ^ (1 - 1 / p.toReal)) *
      (η ^ k / ((η ^ k) ^ (1 / p.toReal) * w (h ^ k))) := by
    intro s k
    refine (hφn s k).trans (le_of_eq ?_)
    have h1 := hηn k
    have h2 := hηr k
    have h3 := hw (h ^ k)
    have h4 := hCpos s
    rw [hAμ, Real.mul_rpow h1.le hm.le, Real.rpow_sub h1, Real.rpow_one]
    field_simp
  obtain ⟨M, hMc, hM0, hM1, hMi⟩ := Scalar.group_core (𝕜 := 𝕜) φ E η hη
    (fun n => (η ^ n) ^ (1 / p.toReal) * w (h ^ n)) (fun n => mul_pos (hηr n) (hw _)) C hv1 hv2
    (N * μ.real U ^ (1 / p.toReal)) hEn' (fun s => N * Cs s * μ.real U ^ (1 - 1 / p.toReal)) hφn'
    (fun s m => (μ.real (A s m ∩ U) : 𝕜))
    (fun s n m => by rw [hφE, hToep, RCLike.ofReal_mul])
    (by
      rw [hA1, hT0, Set.inter_self]
      exact RCLike.ofReal_ne_zero.mpr hm.ne')
    (fun m hm0 => by
      have h1 : A 1 m ∩ U = ∅ := by
        have h2 := hTd m 0 hm0
        rwa [hT0, ← hA1] at h2
      rw [h1, measureReal_empty, RCLike.ofReal_zero])
  refine ⟨M, hMc, hM0, hM1, fun F hF t F' hF' => hMi F hF t F' fun s k => ?_⟩
  rw [hφ, hφ, Scalar.setInt_translate (𝕜 := 𝕜) μ t hF']
  have h3 : (fun x => t * x) ⁻¹' A s k = A (s * t) k := by
    ext x
    show s * (t * x) ∈ T k ↔ s * t * x ∈ T k
    rw [mul_assoc]
  rw [h3]

omit [T2Space G] in
lemma lcg_case_discrete (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (p : ℝ≥0∞)
    [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x) (hwm : Measurable w)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x)
    (h : G) (B : Set G) (hB : B ∈ 𝓝 (1 : G)) (hBh : ∀ n : ℤ, h ^ n ∈ B → n = 0) :
    ∃ M : Submodule ℂ (WL μ w p), IsClosed (M : Set (WL μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : G, ∀ F' : WL μ w p, (F' =ᵐ[μ] fun x => F (s⁻¹ * x)) → F' ∈ M :=
  Scalar.lcg_case_discrete (𝕜 := ℂ) μ p hp w hw hwm hW h B hB hBh

end lcg_discrete2

section lcg_main
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Theorem 5** (all locally compact groups). `G ≠ 1` a locally compact Hausdorff group with a
(regular, left) Haar measure `μ`; `w > 0` Borel, bounded and bounded below on compact sets, with
`sup_x w (s x) / w x < ∞` for every `s`; `1 ≤ p < ∞`.  Then `L^p(G, w) = L^p(G, w ^ p dμ)` has a
closed subspace, neither `0` nor everything, which contains with `F` every left translate
`x ↦ F (s⁻¹ x)`. -/
theorem Scalar.lcg_left_invariant_subspace {𝕜 : Type*} [RCLike 𝕜] [Nontrivial G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ M : Submodule 𝕜 (Scalar.WL 𝕜 μ w p), IsClosed (M : Set (Scalar.WL 𝕜 μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : G, ∀ F' : Scalar.WL 𝕜 μ w p, (F' =ᵐ[μ] fun x => F (s⁻¹ * x)) → F' ∈ M := by
  obtain ⟨h, hh⟩ := exists_ne (1 : G)
  rcases weil_dichotomy h with ⟨K, hK, hhK⟩ | ⟨B, hB, hBh⟩
  · exact Scalar.lcg_case_compact (𝕜 := 𝕜) μ p hp w hw hwm hwK h hh K hK hhK
  · exact Scalar.lcg_case_discrete (𝕜 := 𝕜) μ p hp w hw hwm hW h B hB hBh

theorem lcg_left_invariant_subspace [Nontrivial G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ M : Submodule ℂ (WL μ w p), IsClosed (M : Set (WL μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : G, ∀ F' : WL μ w p, (F' =ᵐ[μ] fun x => F (s⁻¹ * x)) → F' ∈ M :=
  Scalar.lcg_left_invariant_subspace (𝕜 := ℂ) μ p hp w hw hwm hwK hW

end lcg_main

/-! ## 17. Operator form of Theorem 5 (locally compact groups) -/

section lcg_translation
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

lemma map_wMeasure_le (μ : Measure G) [μ.IsMulLeftInvariant] (p : ℝ≥0∞) (w : G → ℝ)
    (hwm : Measurable w) (s : G) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, w (s * x) ≤ C * w x) :
    Measure.map (fun x => s⁻¹ * x) (wMeasure μ w p) ≤
      (ENNReal.ofReal C ^ p.toReal) • wMeasure μ w p := by
  rw [Measure.le_iff]
  intro S hS
  have hg : Measurable fun x : G => s⁻¹ * x := measurable_const_mul _
  have hd := measurable_density (p := p) hwm
  rw [Measure.map_apply hg hS, smul_apply, smul_eq_mul, wMeasure, withDensity_apply _ (hg hS),
    withDensity_apply _ hS, ← lintegral_indicator (hg hS), ← lintegral_mul_left_eq_self _ s,
    ← lintegral_const_mul _ hd, ← lintegral_indicator hS]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ S
  · have hz' : s * z ∈ (fun x : G => s⁻¹ * x) ⁻¹' S := by
      show s⁻¹ * (s * z) ∈ S
      rwa [inv_mul_cancel_left]
    rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz,
      ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hC z)) ENNReal.toReal_nonneg
  · have hz' : s * z ∉ (fun x : G => s⁻¹ * x) ⁻¹' S := by
      show ¬ s⁻¹ * (s * z) ∈ S
      rwa [inv_mul_cancel_left]
    rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]

/-- Left translation by `s` is a bounded operator on `L^p(G, w)`, of norm at most
`C = sup_x w (s x) / w x`. -/
theorem Scalar.exists_left_translation_lcg {𝕜 : Type*} [RCLike 𝕜] (μ : Measure G) [μ.IsMulLeftInvariant] (p : ℝ≥0∞)
    [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x) (hwm : Measurable w)
    (s : G) (C : ℝ) (hC : ∀ x, w (s * x) ≤ C * w x) :
    ∃ L : Scalar.WL 𝕜 μ w p →L[𝕜] Scalar.WL 𝕜 μ w p, (∀ F, L F =ᵐ[μ] fun x => F (s⁻¹ * x)) ∧ ‖L‖ ≤ C := by
  have hpr := toReal_pos' hp
  have hC0 : 0 ≤ C := by
    have h1 := hC 1
    have h2 := hw (s * 1)
    have h3 := hw 1
    by_contra h
    push Not at h
    nlinarith
  have hle := map_wMeasure_le μ p w hwm s C hC0 hC
  have hg : Measurable fun x : G => s⁻¹ * x := measurable_const_mul _
  have hac : Measure.map (fun x => s⁻¹ * x) (wMeasure μ w p) ≪ wMeasure μ w p :=
    hle.absolutelyContinuous.trans (Measure.smul_absolutelyContinuous)
  have hq : QuasiMeasurePreserving (fun x => s⁻¹ * x) (wMeasure μ w p)
      (wMeasure μ w p) := ⟨hg.aemeasurable, hac⟩
  have hnorm : ∀ F : Scalar.WL 𝕜 μ w p, eLpNorm (fun x => F (s⁻¹ * x)) p (wMeasure μ w p) ≤
      ENNReal.ofReal C * eLpNorm F p (wMeasure μ w p) := by
    intro F
    have hF := MeasureTheory.Lp.memLp F
    have h1 : eLpNorm (fun x => F (s⁻¹ * x)) p (wMeasure μ w p) =
        eLpNorm F p (Measure.map (fun x => s⁻¹ * x) (wMeasure μ w p)) :=
      (eLpNorm_map_measure (hF.aestronglyMeasurable.mono_ac hac) hg.aemeasurable).symm
    rw [h1]
    refine (eLpNorm_mono_measure _ hle).trans ?_
    rw [eLpNorm_smul_measure_of_ne_top hp _ _ hF.aestronglyMeasurable, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) zero_le
    rw [← ENNReal.rpow_mul]
    have h2 : p.toReal * (1 / p).toReal = 1 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one]
      field_simp
    rw [h2, ENNReal.rpow_one]
  have hfin : ∀ F : Scalar.WL 𝕜 μ w p, ENNReal.ofReal C * eLpNorm F p (wMeasure μ w p) ≠ ⊤ := fun F =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (MeasureTheory.Lp.memLp F).eLpNorm_ne_top
  have hmem : ∀ F : Scalar.WL 𝕜 μ w p, MemLp (fun x => F (s⁻¹ * x)) p (wMeasure μ w p) := fun F =>
    (memLp_iff_eLpNorm_of_ne_zero p_ne_zero).2 ((hnorm F).trans_lt (hfin F).lt_top)
  let L : Scalar.WL 𝕜 μ w p →ₗ[𝕜] Scalar.WL 𝕜 μ w p :=
    { toFun := fun F => (hmem F).toLp _
      map_add' := by
        intro F F'
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hq.ae_eq_comp (MeasureTheory.Lp.coeFn_add F F')] with x hx
        simpa only [Function.comp_apply, Pi.add_apply] using hx
      map_smul' := by
        intro z F
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hq.ae_eq_comp (MeasureTheory.Lp.coeFn_smul z F)] with x hx
        simpa only [Function.comp_apply, Pi.smul_apply] using hx }
  have hb : ∀ F, ‖L F‖ ≤ C * ‖F‖ := by
    intro F
    have h1 : ‖L F‖ = (eLpNorm (fun x => F (s⁻¹ * x)) p (wMeasure μ w p)).toReal :=
      MeasureTheory.Lp.norm_toLp _ (hmem F)
    rw [h1, MeasureTheory.Lp.norm_def]
    have h2 := ENNReal.toReal_mono (hfin F) (hnorm F)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at h2
  refine ⟨L.mkContinuous C hb, fun F => ?_, L.mkContinuous_norm_le hC0 hb⟩
  exact (ac_wMeasure hwm hw).ae_le (hmem F).coeFn_toLp

theorem exists_left_translation_lcg (μ : Measure G) [μ.IsMulLeftInvariant] (p : ℝ≥0∞)
    [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x) (hwm : Measurable w)
    (s : G) (C : ℝ) (hC : ∀ x, w (s * x) ≤ C * w x) :
    ∃ L : WL μ w p →L[ℂ] WL μ w p, (∀ F, L F =ᵐ[μ] fun x => F (s⁻¹ * x)) ∧ ‖L‖ ≤ C :=
  Scalar.exists_left_translation_lcg (𝕜 := ℂ) μ p hp w hw hwm s C hC

/-- **Theorem 5, operator form**: the left translations are bounded operators on `L^p(G, w)` and
have a common nontrivial closed invariant subspace. -/
theorem Scalar.lcg_left_translations {𝕜 : Type*} [RCLike 𝕜] [LocallyCompactSpace G] [T2Space G] [Nontrivial G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ L : G → Scalar.WL 𝕜 μ w p →L[𝕜] Scalar.WL 𝕜 μ w p, (∀ s F, L s F =ᵐ[μ] fun x => F (s⁻¹ * x)) ∧
      ∃ M : Submodule 𝕜 (Scalar.WL 𝕜 μ w p), IsClosed (M : Set (Scalar.WL 𝕜 μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ s, ∀ F ∈ M, L s F ∈ M := by
  obtain ⟨M, h1, h2, h3, h4⟩ := Scalar.lcg_left_invariant_subspace (𝕜 := 𝕜) μ p hp w hw hwm hwK hW
  choose C hC using hW
  choose L hL _ using fun s => Scalar.exists_left_translation_lcg (𝕜 := 𝕜) μ p hp w hw hwm s (C s) (hC s)
  exact ⟨L, hL, M, h1, h2, h3, fun s F hF => h4 F hF s (L s F) (hL s F)⟩

theorem lcg_left_translations [LocallyCompactSpace G] [T2Space G] [Nontrivial G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ L : G → WL μ w p →L[ℂ] WL μ w p, (∀ s F, L s F =ᵐ[μ] fun x => F (s⁻¹ * x)) ∧
      ∃ M : Submodule ℂ (WL μ w p), IsClosed (M : Set (WL μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ s, ∀ F ∈ M, L s F ∈ M :=
  Scalar.lcg_left_translations (𝕜 := ℂ) μ p hp w hw hwm hwK hW

/-- The translation operators of Theorem 5 form a representation. For each `s` they have
the indicated norm bound and map the common invariant subspace onto itself. -/
theorem Scalar.lcg_left_action {𝕜 : Type*} [RCLike 𝕜] [LocallyCompactSpace G] [T2Space G] [Nontrivial G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ L : G → Scalar.WL 𝕜 μ w p →L[𝕜] Scalar.WL 𝕜 μ w p,
      (∀ s F, L s F =ᵐ[μ] fun x => F (s⁻¹ * x)) ∧
      (∀ s C, (∀ x, w (s * x) ≤ C * w x) → ‖L s‖ ≤ C) ∧
      L 1 = ContinuousLinearMap.id 𝕜 _ ∧ (∀ s t, L s ∘L L t = L (s * t)) ∧
      ∃ M : Submodule 𝕜 (Scalar.WL 𝕜 μ w p), IsClosed (M : Set (Scalar.WL 𝕜 μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ s, L s '' (M : Set (Scalar.WL 𝕜 μ w p)) = M := by
  obtain ⟨L, hL, M, hMc, hM₀, hM₁, hM⟩ := Scalar.lcg_left_translations (𝕜 := 𝕜) μ p hp w hw hwm hwK hW
  have extμ : ∀ {F H : Scalar.WL 𝕜 μ w p}, F =ᵐ[μ] H → F = H :=
    fun h => MeasureTheory.Lp.ext (wMeasure_ac.ae_le h)
  have hone : L 1 = ContinuousLinearMap.id 𝕜 _ := by
    ext1 F
    apply extμ
    simpa only [inv_one, one_mul, ContinuousLinearMap.id_apply] using hL 1 F
  have hmul : ∀ s t, L s ∘L L t = L (s * t) := by
    intro s t
    ext1 F
    rw [ContinuousLinearMap.comp_apply]
    apply extμ
    refine (hL s (L t F)).trans (EventuallyEq.trans ?_ (hL (s * t) F).symm)
    have h := (measurePreserving_mul_left μ s⁻¹).quasiMeasurePreserving.ae_eq_comp (hL t F)
    simpa only [Function.comp_def, mul_inv_rev, mul_assoc] using h
  refine ⟨L, hL, ?_, hone, hmul, M, hMc, hM₀, hM₁, ?_⟩
  · intro s C hC
    obtain ⟨T, hT, hbound⟩ := Scalar.exists_left_translation_lcg (𝕜 := 𝕜) μ p hp w hw hwm s C hC
    have heq : L s = T := by
      ext1 F
      exact extμ ((hL s F).trans (hT F).symm)
    rwa [heq]
  · intro s
    apply Set.Subset.antisymm
    · rintro _ ⟨F, hF, rfl⟩
      exact hM s F hF
    · intro F hF
      refine ⟨L s⁻¹ F, hM s⁻¹ F hF, ?_⟩
      rw [← ContinuousLinearMap.comp_apply, hmul, mul_inv_cancel, hone,
        ContinuousLinearMap.id_apply]

theorem lcg_left_action [LocallyCompactSpace G] [T2Space G] [Nontrivial G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ L : G → WL μ w p →L[ℂ] WL μ w p,
      (∀ s F, L s F =ᵐ[μ] fun x => F (s⁻¹ * x)) ∧
      (∀ s C, (∀ x, w (s * x) ≤ C * w x) → ‖L s‖ ≤ C) ∧
      L 1 = ContinuousLinearMap.id ℂ _ ∧ (∀ s t, L s ∘L L t = L (s * t)) ∧
      ∃ M : Submodule ℂ (WL μ w p), IsClosed (M : Set (WL μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ s, L s '' (M : Set (WL μ w p)) = M :=
  Scalar.lcg_left_action (𝕜 := ℂ) μ p hp w hw hwm hwK hW

/-- **Remark 13.** The real form of the left translation representation and invariant subspace. -/
theorem real_lcg_left_action [LocallyCompactSpace G] [T2Space G] [Nontrivial G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ L : G → Scalar.WL ℝ μ w p →L[ℝ] Scalar.WL ℝ μ w p,
      (∀ s F, L s F =ᵐ[μ] fun x => F (s⁻¹ * x)) ∧
      (∀ s C, (∀ x, w (s * x) ≤ C * w x) → ‖L s‖ ≤ C) ∧
      L 1 = ContinuousLinearMap.id ℝ _ ∧ (∀ s t, L s ∘L L t = L (s * t)) ∧
      ∃ M : Submodule ℝ (Scalar.WL ℝ μ w p), IsClosed (M : Set (Scalar.WL ℝ μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ s, L s '' (M : Set (Scalar.WL ℝ μ w p)) = M :=
  Scalar.lcg_left_action (𝕜 := ℝ) μ p hp w hw hwm hwK hW

end lcg_translation

/-! ## 18. Weighted norms, additive groups and the real line -/

section lcg_checks

/-- `∫ g w ^ p dμ` -/
lemma lintegral_wMeasure {G : Type*} [MeasurableSpace G] {μ : Measure G} {w : G → ℝ} {p : ℝ≥0∞}
    (hwm : Measurable w) (g : G → ℝ≥0∞) (hg : AEMeasurable g (wMeasure μ w p)) :
    ∫⁻ x, g x ∂(wMeasure μ w p) = ∫⁻ x, ENNReal.ofReal (w x) ^ p.toReal * g x ∂μ := by
  unfold wMeasure at hg ⊢
  exact lintegral_withDensity_eq_lintegral_mul₀' (measurable_density hwm).aemeasurable hg

/-- `‖F‖ ^ p = ∫ (w |F|) ^ p dμ` in `L^p(G, w)`. -/
lemma wl_norm_rpow {G : Type*} [MeasurableSpace G] {μ : Measure G} {w : G → ℝ} {p : ℝ≥0∞}
    [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (hwm : Measurable w) (F : WL μ w p) :
    ENNReal.ofReal ‖F‖ ^ p.toReal = ∫⁻ x, (ENNReal.ofReal (w x) * ‖F x‖ₑ) ^ p.toReal ∂μ := by
  have hpr := toReal_pos' hp
  have hF := MeasureTheory.Lp.memLp F
  have h1 : ENNReal.ofReal ‖F‖ = eLpNorm F p (wMeasure μ w p) := by
    rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal hF.eLpNorm_ne_top]
  rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal p_ne_zero hp hF.aestronglyMeasurable,
    ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one,
    lintegral_wMeasure hwm _ (hF.aestronglyMeasurable.eNorm.pow_const _)]
  exact lintegral_congr fun x => (ENNReal.mul_rpow_of_nonneg _ _ hpr.le).symm

/-- every measurable `F` with `∫ (w |F|) ^ p dμ < ∞` belongs to
`L^p(G, w)`. -/
lemma wl_exists {G : Type*} [MeasurableSpace G] {μ : Measure G} {w : G → ℝ} {p : ℝ≥0∞}
    [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (hwm : Measurable w) (hw : ∀ x, 0 < w x) (F : G → ℂ)
    (hF : Measurable F) (hFi : ∫⁻ x, (ENNReal.ofReal (w x) * ‖F x‖ₑ) ^ p.toReal ∂μ < ⊤) :
    ∃ F' : WL μ w p, F' =ᵐ[μ] F := by
  have hpr := toReal_pos' hp
  have hFm : AEStronglyMeasurable F (wMeasure μ w p) := hF.aestronglyMeasurable
  have h4 : MemLp F p (wMeasure μ w p) := by
    refine (memLp_iff_eLpNorm_of_ne_zero p_ne_zero).2 ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p_ne_zero hp hFm,
      lintegral_wMeasure hwm _ (hFm.eNorm.pow_const _)]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    refine lt_of_eq_of_lt ?_ hFi
    exact lintegral_congr fun x => (ENNReal.mul_rpow_of_nonneg _ _ hpr.le).symm
  exact ⟨h4.toLp F, (ac_wMeasure hwm hw).ae_le h4.coeFn_toLp⟩

/-- **Theorem 5 in additive notation** (e.g. for `G = ℝ`, see `real_line`). -/
theorem lcg_left_invariant_subspace_add {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [Nontrivial G] (μ : Measure G) [hμ : μ.IsAddHaarMeasure] [hμr : μ.Regular]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s + x) ≤ C * w x) :
    ∃ M : Submodule ℂ (WL μ w p), IsClosed (M : Set (WL μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : G, ∀ F' : WL μ w p, (F' =ᵐ[μ] fun x => F (-s + x)) → F' ∈ M := by
  let μ' : Measure (Multiplicative G) := μ
  have h1 : μ'.IsHaarMeasure :=
    { lt_top_of_isCompact := fun K hK => hμ.toIsFiniteMeasureOnCompacts.lt_top_of_isCompact hK
      map_mul_left_eq_self := fun g => hμ.toIsAddLeftInvariant.map_add_left_eq_self g.toAdd
      open_pos := fun U hU hU' => hμ.toIsOpenPosMeasure.open_pos U hU hU' }
  have h2 : μ'.Regular := hμr
  have h3 : T2Space (Multiplicative G) := ‹T2Space G›
  exact lcg_left_invariant_subspace (G := Multiplicative G) μ' p hp w hw hwm hwK hW

/-- The hypotheses on the measure are satisfied by `Measure.haar`, on every nontrivial locally
compact Hausdorff group with its Borel `σ`-algebra. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Nontrivial G]
    (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : G → ℝ) (hw : ∀ x, 0 < w x)
    (hwm : Measurable w)
    (hwK : ∀ K : Set G, IsCompact K → ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x ∧ w x ≤ C)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ M : Submodule ℂ (WL (Measure.haar : Measure G) w p),
      IsClosed (M : Set (WL (Measure.haar : Measure G) w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : G, ∀ F' : WL (Measure.haar : Measure G) w p,
        (F' =ᵐ[Measure.haar] fun x => F (s⁻¹ * x)) → F' ∈ M :=
  lcg_left_invariant_subspace Measure.haar p hp w hw hwm hwK hW

/-- `G = ℝ` with Lebesgue measure and a continuous weight (Domar 1981). -/
theorem real_line (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℝ → ℝ) (hw : ∀ x, 0 < w x)
    (hwc : Continuous w) (hW : ∀ s : ℝ, ∃ C : ℝ, ∀ x, w (s + x) ≤ C * w x) :
    ∃ M : Submodule ℂ (WL (volume : Measure ℝ) w p),
      IsClosed (M : Set (WL (volume : Measure ℝ) w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : ℝ, ∀ F' : WL (volume : Measure ℝ) w p,
        (F' =ᵐ[volume] fun x => F (x - s)) → F' ∈ M := by
  obtain ⟨M, hMc, hM0, hM1, hM⟩ := lcg_left_invariant_subspace_add (volume : Measure ℝ) p hp w hw
    hwc.measurable (fun K hK => by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, 1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
      · obtain ⟨a, _, ha⟩ := hK.exists_isMinOn hne hwc.continuousOn
        obtain ⟨b, _, hb⟩ := hK.exists_isMaxOn hne hwc.continuousOn
        exact ⟨w a, w b, hw a, fun x hx => ⟨ha hx, hb hx⟩⟩) hW
  refine ⟨M, hMc, hM0, hM1, fun F hF s F' hF' => hM F hF s F' ?_⟩
  simpa only [neg_add_eq_sub] using hF'

/-- The discrete case is contained in the general one: for a discrete group, `p < ∞` and
`μ` the counting measure the hypotheses on `w` reduce to positivity and boundedness of
`w (s x) / w x`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [Nontrivial G] (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (w : G → ℝ) (hw : ∀ g, 0 < w g)
    (hW : ∀ s : G, ∃ C : ℝ, ∀ x, w (s * x) ≤ C * w x) :
    ∃ M : Submodule ℂ (WL μ w p), IsClosed (M : Set (WL μ w p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ F ∈ M, ∀ s : G, ∀ F' : WL μ w p, (F' =ᵐ[μ] fun x => F (s⁻¹ * x)) → F' ∈ M := by
  refine lcg_left_invariant_subspace μ p hp w hw (continuous_of_discreteTopology.measurable)
    (fun K hK => ?_) hW
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  · have hwc : Continuous w := continuous_of_discreteTopology
    obtain ⟨a, _, ha⟩ := hK.exists_isMinOn hne hwc.continuousOn
    obtain ⟨b, _, hb⟩ := hK.exists_isMaxOn hne hwc.continuousOn
    exact ⟨w a, w b, hw a, fun x hx => ⟨ha hx, hb hx⟩⟩

end lcg_checks

end locallyCompact

end TI

#print axioms TI.gbws_hyperinvariant
#print axioms TI.gbws_hyperinvariant_of_bounded
#print axioms TI.finite_multiplicity_hyperinvariant
#print axioms TI.matrix_weighted_shift_hyperinvariant
#print axioms TI.discrete_group_left_invariant_subspace
#print axioms TI.discrete_group_left_translations
#print axioms TI.lcg_left_invariant_subspace
#print axioms TI.lcg_left_translations
#print axioms TI.lcg_left_invariant_subspace_add
#print axioms TI.real_line
#print axioms TI.hilbert_weighted_shift_hyperinvariant
#print axioms TI.exists_translation_invariant_subspace_c0
#print axioms TI.invertible_weighted_shift_not_unicellular

#print axioms TI.hasNHS_of_shift
#print axioms TI.hasNHS_of_orbit
#print axioms TI.lp_translation_action
#print axioms TI.c0_translation_action
#print axioms TI.real_lp_translation_action
#print axioms TI.real_c0_translation_action
#print axioms TI.matrix_coordinate_hyperinvariant
#print axioms TI.lcg_left_action
#print axioms TI.real_lcg_left_action
