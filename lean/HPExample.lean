module

public import ShiftModels

@[expose] public section

/-!
# A nonempty Hamid–Pearcy class with equal limits

Use one diagonal entry at every rational strictly between 1/2 and 1.
Both strong limits are the same. Their spectrum contains both endpoints
and neither endpoint is an eigenvalue.
-/

open Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace TI.HPExample

abbrev J := ↥(Set.Ioo (1/2 : ℚ) 1)
abbrev H := lp (fun _ : J => ℂ) 2
abbrev X := lp (fun _ : ℤ => H) 2

def a (i : J) : ℝ := i.val

lemma a_mem (i : J) : a i ∈ Set.Ioo (1/2 : ℝ) 1 := by
  unfold a
  constructor
  · simpa using (Rat.cast_lt (K := ℝ)).mpr i.property.1
  · exact_mod_cast i.property.2

def e (i : J) : H := lp.single 2 i (1 : ℂ)

lemma e_ne (i : J) : e i ≠ 0 := by
  intro he
  have h : e i i = 0 := congrArg (fun x : H => x i) he
  rw [e, lp.single_apply_self] at h
  exact one_ne_zero h

local instance : Nontrivial H :=
  let i : J := ⟨3/4, by constructor <;> norm_num⟩
  ⟨e i, 0, e_ne i⟩

theorem fibre : TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H := by
  let b : HilbertBasis J ℂ H := default
  let : Infinite J := Set.Ioo.infinite (by norm_num : (1/2 : ℚ) < 1)
  constructor
  · have hs : TopologicalSpace.IsSeparable
        ((Submodule.span ℂ (Set.range b)).topologicalClosure : Set H) :=
      ((Set.countable_range b).isSeparable.span (R := ℂ)).closure
    rw [b.dense_span] at hs
    exact TopologicalSpace.isSeparable_univ_iff.mp hs
  · intro h
    exact Module.Finite.not_linearIndependent_of_infinite b b.orthonormal.linearIndependent

def A : H →L[ℂ] H :=
  lp.mapCLM 2 (fun i : J => (a i : ℂ) • (1 : ℂ →L[ℂ] ℂ)) zero_le_one
    (fun i => by
      rw [norm_smul, norm_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1/2) (a_mem i).1.le)]
      exact (a_mem i).2.le)

lemma A_apply (x : H) (i : J) : A x i = (a i : ℂ) * x i := rfl

private lemma diagonal_nonneg (T : H →L[ℂ] H) (b : J → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ht : ∀ x i, T x i = (b i : ℂ) * x i) : 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  let s := ∑' i, b i * ‖x i‖ ^ 2
  have h : ⟪T x, x⟫_ℂ = (s : ℂ) := by
    unfold s
    rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun i => ?_
    rw [ht]
    change ⟪(b i : ℂ) • x i, x i⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  rw [h]
  exact ⟨rfl, show 0 ≤ s from tsum_nonneg (fun i => mul_nonneg (hb i) (sq_nonneg _))⟩

theorem A_nonneg : 0 ≤ A :=
  diagonal_nonneg A a (fun i => le_trans (by norm_num : (0 : ℝ) ≤ 1/2) (a_mem i).1.le) A_apply

theorem bounds : algebraMap ℝ (H →L[ℂ] H) (1/2) ≤ A ∧
    A ≤ algebraMap ℝ (H →L[ℂ] H) 1 := by
  constructor
  · rw [← sub_nonneg]
    refine diagonal_nonneg _ (fun i => a i - 1/2) (fun i => sub_nonneg.mpr (a_mem i).1.le) ?_
    intro x i
    change A x i - (1/2 : ℝ) • x i = _
    rw [A_apply, Complex.real_smul, Complex.ofReal_sub, sub_mul]
  · rw [← sub_nonneg]
    refine diagonal_nonneg _ (fun i => 1 - a i) (fun i => sub_nonneg.mpr (a_mem i).2.le) ?_
    intro x i
    change (1 : ℝ) • x i - A x i = _
    rw [A_apply, Complex.real_smul, Complex.ofReal_sub, sub_mul]

lemma eigen (i : J) : A (e i) = (a i : ℂ) • e i := by
  apply lp.ext
  funext j
  change A (e i) j = (a i : ℂ) * e i j
  rw [A_apply]
  by_cases h : j = i
  · rw [h]
  · rw [show e i j = 0 from lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]

theorem eigenvalues (w : ℂ) :
    Module.End.HasEigenvalue A.toLinearMap w ↔ ∃ i : J, w = (a i : ℂ) := by
  constructor
  · intro hw
    obtain ⟨x, hx⟩ := hw.exists_hasEigenvector
    have hn : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx.2 (lp.ext (funext h))
    obtain ⟨i, hi⟩ := hn
    have h : A x = w • x := hx.apply_eq_smul
    have he : (a i : ℂ) * x i = w * x i := congrArg (fun y : H => y i) h
    exact ⟨i, (mul_right_cancel₀ hi he).symm⟩
  · rintro ⟨i, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := e i)
      ⟨Module.End.mem_eigenspace_iff.mpr (eigen i), e_ne i⟩

theorem point_spectrum (w : ℂ) (hw : Module.End.HasEigenvalue A.toLinearMap w) :
    w ∈ Complex.ofReal '' Set.Ioo (1/2 : ℝ) 1 := by
  obtain ⟨i, rfl⟩ := (eigenvalues w).mp hw
  exact Set.mem_image_of_mem _ (a_mem i)

lemma a_spectral (i : J) : a i ∈ spectrum ℝ A := by
  rw [← (IsSelfAdjoint.of_nonneg A_nonneg).coe_mem_spectrum_complex]
  intro hn
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) (a i : ℂ) - A) := hn
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  apply e_ne i
  apply hi
  rw [map_zero]
  change (a i : ℂ) • e i - A (e i) = 0
  rw [eigen, sub_self]

theorem real_spectrum : spectrum ℝ A = Set.Icc (1/2 : ℝ) 1 := by
  have hs := IsSelfAdjoint.of_nonneg A_nonneg
  refine Set.Subset.antisymm (fun x hx => ⟨(algebraMap_le_iff_le_spectrum hs).mp bounds.1 x hx,
    (le_algebraMap_iff_spectrum_le hs).mp bounds.2 x hx⟩) ?_
  rw [← closure_Ioo (by norm_num : (1/2 : ℝ) ≠ 1)]
  refine closure_minimal ?_ (spectrum.isClosed ℝ A)
  intro x hx
  apply (spectrum.isClosed ℝ A).closure_subset
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min hx.2 (lt_add_of_pos_right x hε))
  have hq₀ : (1/2 : ℝ) < q := hx.1.trans hq
  have hq₁ : (q : ℝ) < 1 := hq'.trans_le (min_le_left _ _)
  have low : (1/2 : ℚ) < q := (Rat.cast_lt (K := ℝ)).mp (by simpa using hq₀)
  let i : J := ⟨q, low, by exact_mod_cast hq₁⟩
  refine ⟨(q : ℝ), a_spectral i, ?_⟩
  rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
  linarith [hq'.trans_le (min_le_right _ _)]

theorem complex_spectrum : spectrum ℂ A = Complex.ofReal '' Set.Icc (1/2 : ℝ) 1 := by
  rw [← (IsSelfAdjoint.of_nonneg A_nonneg).spectrumRestricts.algebraMap_image, real_spectrum]
  rfl

def P : ℤ → H →L[ℂ] H := fun _ => A

/-- Both limiting operators in Definition 2.1 are A. -/
theorem hypotheses :
    (∀ n, 0 ≤ P n ∧ algebraMap ℝ (H →L[ℂ] H) (1/2) ≤ P n ∧
      P n ≤ algebraMap ℝ (H →L[ℂ] H) 1) ∧
    (∀ m n, Commute (P m) (P n)) ∧
    (∀ x, Tendsto (fun n : ℕ => P (n : ℤ) x) atTop (𝓝 (A x))) ∧
    (∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (A x))) ∧
    spectrum ℂ A = Complex.ofReal '' Set.Icc (1/2 : ℝ) 1 ∧
    ∀ w : ℂ, Module.End.HasEigenvalue A.toLinearMap w →
      w ∈ Complex.ofReal '' Set.Ioo (1/2 : ℝ) 1 :=
  ⟨fun _ => ⟨A_nonneg, bounds⟩, fun _ _ => Commute.refl A,
    fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, complex_spectrum, point_spectrum⟩

theorem constant_example :
    ∃ T : X →L[ℂ] X, (∀ x (j : ℤ), T x (j - 1) =
      (if j < 0 then A else if j ≤ 1 then 1 else A) (x j)) ∧
      ∃ M : ℝ → Submodule ℂ X, StrictMonoOn M (Set.Ioo (1/2 : ℝ) 1) ∧
        ∀ r ∈ Set.Ioo (1/2 : ℝ) 1, IsClosed (M r : Set X) ∧ M r ≠ ⊥ ∧ M r ≠ ⊤ ∧
          ∀ C : X →L[ℂ] X, C ∘L T = T ∘L C → ∀ x ∈ M r, C x ∈ M r := by
  obtain ⟨hp₀, hc, _, ht, _, _⟩ := hypotheses
  have hp (n) : 0 ≤ P n := (hp₀ n).1
  have hb (n) : spectrum ℝ (P n) ⊆ Set.Icc (1/2 : ℝ) 1 := real_spectrum.subset
  obtain ⟨T, hT⟩ := TI.hamid_pearcy_operator P (1/2) hp hb
  exact ⟨T, hT, TI.hamid_pearcy_chain P T hT (1/2) (by norm_num) (by norm_num)
    hp hb hc A ht real_spectrum.symm.subset⟩

end TI.HPExample

#print axioms TI.HPExample.fibre
#print axioms TI.HPExample.bounds
#print axioms TI.HPExample.eigenvalues
#print axioms TI.HPExample.real_spectrum
#print axioms TI.HPExample.complex_spectrum
#print axioms TI.HPExample.point_spectrum
#print axioms TI.HPExample.hypotheses
#print axioms TI.HPExample.constant_example
