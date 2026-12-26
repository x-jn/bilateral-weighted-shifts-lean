module

public import FibreResults
public import SpectralCut
public import StrongCalculus
public import ProductRoots

@[expose] public section

/-!
# Invariance from a strong limit of positive roots

The family tested on a subsequence of powers contains the commutant and
is closed under composition. Only the zero coordinate of each operator is
needed for the spectral estimate. All arguments on the sequence space use
individual coordinates and vectors supported at one index, including for
the supremum norm.
-/

open Filter Topology
open scoped ENNReal
noncomputable section
namespace TI.Spectral

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A bound on the action of an operator measured after selected powers of `T`.
The constant is independent of the power and the vector. -/
def PowerBound (T : E →L[ℂ] E) (k : ℕ → ℕ) (C : E →L[ℂ] E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ j x, ‖(T ^ k j) (C x)‖ ≤ K * ‖(T ^ k j) x‖

/-- The commutant satisfies the power bound on every sequence of indices. -/
theorem powerBound_of_commutes {T C : E →L[ℂ] E} (k : ℕ → ℕ)
    (h : C ∘L T = T ∘L C) : PowerBound T k C := by
  have hc : Commute T C := h.symm
  refine ⟨‖C‖, norm_nonneg _, fun j x => ?_⟩
  have he : (T ^ k j) (C x) = C ((T ^ k j) x) :=
    congrArg (fun F : E →L[ℂ] E => F x) (hc.pow_left (k j)).eq
  rw [he]
  exact C.le_opNorm _

private lemma powerBound_comp {T C D : E →L[ℂ] E} {k : ℕ → ℕ}
    (hC : PowerBound T k C) (hD : PowerBound T k D) : PowerBound T k (C ∘L D) := by
  obtain ⟨K, hK, hC⟩ := hC
  obtain ⟨J, hJ, hD⟩ := hD
  refine ⟨K * J, mul_nonneg hK hJ, fun j x => ?_⟩
  rw [ContinuousLinearMap.comp_apply, mul_assoc]
  exact (hC j _).trans (mul_le_mul_of_nonneg_left (hD j x) hK)

end Families

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma root_norm [CompleteSpace H] {R W : H →L[ℂ] H} {n : ℕ}
    (hR : 0 ≤ R) (he : R ^ (2 * n) = star W * W) (u : H) :
    ‖(R ^ n) u‖ = ‖W u‖ := by
  have h : ContinuousLinearMap.adjoint (R ^ n) ∘L (R ^ n) =
      ContinuousLinearMap.adjoint W ∘L W := by
    change star (R ^ n) * R ^ n = star W * W
    rw [star_pow, (IsSelfAdjoint.of_nonneg hR).star_eq, ← pow_add, ← two_mul, he]
  rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,
    ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left W, h]

private lemma power_coordinate {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (n : ℕ) (x : lp (fun _ : ℤ => H) p) : (T ^ n) x n = W n (x 0) := by
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, hs]
    change T ((T ^ n) x) (n + 1 : ℤ) = A n (W n (x 0))
    rw [hT, ih]

private lemma power_single {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (n : ℕ) (u : H) : (T ^ n) (lp.single p 0 u) = lp.single p (n : ℤ) (W n u) := by
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, hs]
    change T ((T ^ n) (lp.single p 0 u)) = lp.single p (n + 1 : ℤ) (A n (W n u))
    rw [ih, Scalar.fibre_single A T hT]

/-- A vector cut off below a is sent to zero by every compressed
upper cutoff at b, for arbitrary thresholds 0 < a < b. -/
theorem block_separation [CompleteSpace H] [Nontrivial H] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (R : ℕ → H →L[ℂ] H) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hR : ∀ j, 0 ≤ R j) (hpow : ∀ j, R j ^ (2 * k j) = star (W (k j)) * W (k j))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun j => R j x) atTop (𝓝 (L x)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (C : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p) (hC : PowerBound T k C) (x : H) :
    cfc (fun t => ramp (t - b)) L
      (C (lp.single p 0 (cfc (fun t => ramp (a - t)) L x)) 0) = 0 := by
  have hL := strong_nonneg hR ht
  let r := a / b
  have hr₀ : 0 ≤ r := (div_pos ha (ha.trans hab)).le
  have hr₁ : r < 1 := (div_lt_one (ha.trans hab)).mpr hab
  let l : ℝ → ℝ := fun t => ramp (a - t)
  let h : ℝ → ℝ := fun t => ramp (t - b)
  have hl : Continuous l := by unfold l ramp; fun_prop
  have hh : Continuous h := by unfold h ramp; fun_prop
  let J := lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H) p 0
  let P := lp.evalCLM ℂ (fun _ : ℤ => H) p 0
  obtain ⟨K, hK, hC⟩ := hC
  let B : H →L[ℂ] H := P ∘L C ∘L J
  have hB (j : ℕ) (u : H) : ‖(R j ^ k j) (B u)‖ ≤ K * ‖(R j ^ k j) u‖ := by
    rw [root_norm (hR j) (hpow j), root_norm (hR j) (hpow j)]
    change ‖W (k j) (C (lp.single p 0 u) 0)‖ ≤ K * ‖W (k j) u‖
    rw [← power_coordinate A T hT W hw hs]
    refine (lp.norm_apply_le_norm p_ne_zero _ _).trans ((hC j _).trans ?_)
    rw [power_single A T hT W hw hs, norm_singleV]
  have hsa : ∀ j, IsSelfAdjoint (R j) := fun j => .of_nonneg (hR j)
  have hsaL : IsSelfAdjoint L := .of_nonneg hL
  have hlow := tendsto_cfc_strong hsa hsaL ht hl x
  have hhigh := tendsto_cfc_strong hsa hsaL ht hh
  have hconv := tendsto_apply_strong hhigh (B.continuous.continuousAt.tendsto.comp hlow)
  have hzero := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).comp hk).const_mul (K * ‖x‖)
  rw [mul_zero] at hzero
  change cfc h L (B (cfc l L x)) = 0
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  exact le_of_tendsto_of_tendsto' hconv.norm hzero fun j =>
    cutoff_estimate ha hab (R j) B (k j) K (hR j) hK (hB j) x


/-- A monotone family of common closed invariant subspaces, with a strict
inclusion whenever a spectral point of the limit lies in the open gap.
No spectral projection is needed in the construction. -/
theorem root_power_chain [CompleteSpace H] [Nontrivial H] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (R : ℕ → H →L[ℂ] H) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hR : ∀ j, 0 ≤ R j) (hpow : ∀ j, R j ^ (2 * k j) = star (W (k j)) * W (k j))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun j => R j x) atTop (𝓝 (L x))) :
    ∃ M : ℝ → Submodule ℂ (lp (fun _ : ℤ => H) p), Monotone M ∧
      (∀ s, IsClosed (M s : Set (lp (fun _ : ℤ => H) p))) ∧
      (∀ s C, PowerBound T k C → ∀ x ∈ M s, C x ∈ M s) ∧
      ∀ s t c : ℝ, s < c → c < t → c ∈ spectrum ℝ L → M s < M t := by
  let X := lp (fun _ : ℤ => H) p
  let P := lp.evalCLM ℂ (fun _ : ℤ => H) p 0
  let D (b : ℝ) (C : X →L[ℂ] X) := cfc (fun u => ramp (u - b)) L ∘L P ∘L C
  let M (s : ℝ) : Submodule ℂ X :=
    ⨅ b : {b : ℝ // s < b}, ⨅ C : {C : X →L[ℂ] X // PowerBound T k C},
      LinearMap.ker (D b.val C.val).toLinearMap
  have hm (s : ℝ) (x : X) : x ∈ M s ↔
      ∀ b : ℝ, s < b → ∀ C, PowerBound T k C → cfc (fun u => ramp (u - b)) L (C x 0) = 0 := by
    simp only [M, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
    rfl
  have hmono : Monotone M := by
    intro s t hst x hx
    exact (hm _ _).mpr fun b htb => (hm _ _).mp hx b (hst.trans_lt htb)
  refine ⟨M, hmono, ?_, ?_, ?_⟩
  · intro s
    have he : (M s : Set X) =
        ⋂ b : {b : ℝ // s < b}, ⋂ C : {C : X →L[ℂ] X // PowerBound T k C},
          (D b.val C.val) ⁻¹' {0} := by
      ext x
      simp only [SetLike.mem_coe, hm, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        Subtype.forall]
      rfl
    rw [he]
    exact isClosed_iInter fun b => isClosed_iInter fun C =>
      isClosed_singleton.preimage (D b.val C.val).continuous
  · intro s C hC x hx
    exact (hm _ _).mpr fun b hb B hB =>
      (hm _ _).mp hx b hb (B ∘L C) (powerBound_comp hB hC)
  · intro s t c hsc hct hc
    refine lt_of_le_not_ge (hmono (hsc.trans hct).le) ?_
    intro hle
    have hL := strong_nonneg hR ht
    obtain ⟨d, hsd, hdc⟩ := exists_between hsc
    obtain ⟨a, hca, hat⟩ := exists_between hct
    obtain ⟨x, hx⟩ := cutoff_witness hL hc hdc hca
    let v := cfc (fun u => ramp (a - u)) L x
    have ha : 0 < a := (spectrum_nonneg_of_nonneg hL hc).trans_lt hca
    have hv : lp.single p 0 v ∈ M t :=
      (hm _ _).mpr fun b htb C hC =>
        block_separation A T hT W hw hs R k hk hR hpow L ht ha (hat.trans htb) C hC x
    have hz := (hm _ _).mp (hle hv) d hsd (ContinuousLinearMap.id ℂ X)
      (powerBound_of_commutes k (by ext; rfl))
    change cfc (fun u => ramp (u - d)) L ((lp.single p 0 v : X) 0) = 0 at hz
    rw [lp.single_apply_self] at hz
    exact hx hz

/-- Suppose the positive roots of the forward Gram products have a nonscalar
strong limit along `k`. Then one nonzero proper closed subspace is invariant
under every operator satisfying `PowerBound T k`. The weights need not
commute or be invertible. -/
theorem root_power_invariant [CompleteSpace H] [Nontrivial H] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (R : ℕ → H →L[ℂ] H) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hR : ∀ j, 0 ≤ R j) (hpow : ∀ j, R j ^ (2 * k j) = star (W (k j)) * W (k j))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun j => R j x) atTop (𝓝 (L x)))
    (hspec : ∃ a b : ℝ, a ∈ spectrum ℝ L ∧ b ∈ spectrum ℝ L ∧ a < b) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => H) p),
      IsClosed (M : Set (lp (fun _ : ℤ => H) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ C, PowerBound T k C → ∀ x ∈ M, C x ∈ M := by
  obtain ⟨s, t, hsL, htL, hst⟩ := hspec
  obtain ⟨a, hsa, hat⟩ := exists_between hst
  obtain ⟨M, _, hc, hi, hlt⟩ := root_power_chain A T hT W hw hs R k hk hR hpow L ht
  exact ⟨M a, hc a,
    (hlt (s-1) a s (sub_lt_self _ one_pos) hsa hsL).ne_bot,
    (hlt a (t+1) t hat (lt_add_one _) htL).ne_top, hi a⟩

end TI.Spectral

#print axioms TI.Spectral.powerBound_of_commutes
#print axioms TI.Spectral.block_separation
#print axioms TI.Spectral.root_power_chain
#print axioms TI.Spectral.root_power_invariant
