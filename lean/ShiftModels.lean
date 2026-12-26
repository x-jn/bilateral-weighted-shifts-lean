module

public import HamidPearcy

@[expose] public section

/-!
# Two-sided invariance and the original shift model

The reverse implication in the scalar finite-exponent theorem need not
hold for operator weights. We also build the left shift directly from
the spectral bounds in Hamid and Pearcy.
-/

open Filter Topology
noncomputable section
namespace TI

/-- For an invertible operator every hyperinvariant subspace is mapped onto itself. -/
theorem onto_of_hyperinvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E ≃L[ℂ] E) (M : Submodule ℂ E)
    (h : ∀ B : E →L[ℂ] E, B ∘L T.toContinuousLinearMap = T.toContinuousLinearMap ∘L B →
      ∀ x ∈ M, B x ∈ M) : T '' (M : Set E) = M := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (h T.toContinuousLinearMap rfl)) ?_
  have hc : T.symm.toContinuousLinearMap ∘L T.toContinuousLinearMap =
      T.toContinuousLinearMap ∘L T.symm.toContinuousLinearMap := by
    ext1 z
    exact (T.symm_apply_apply z).trans (T.apply_symm_apply z).symm
  intro x hx
  exact ⟨T.symm x, h _ hc x hx, T.apply_symm_apply x⟩

/-- Already for the unweighted shift of multiplicity two there is a closed
subspace mapped onto itself that is moved out of itself by a commuting map. -/
theorem onto_not_hyperinvariant :
    let X := lp (fun _ : ℤ => EuclideanSpace ℂ (Fin 2)) 2
    ∃ (T B : X →L[ℂ] X) (M : Submodule ℂ X),
      (∀ x n, T x (n + 1) = x n) ∧ IsClosed (M : Set X) ∧ T '' (M : Set X) = M ∧
      B ∘L T = T ∘L B ∧ ∃ x ∈ M, B x ∉ M := by
  let V := EuclideanSpace ℂ (Fin 2)
  let X := lp (fun _ : ℤ => V) 2
  obtain ⟨T, hT⟩ := exists_shift 2 (fun _ => (1 : V →L[ℂ] V)) 1 (fun _ => norm_one.le)
  have hs (x : X) (n : ℤ) : T x (n + 1) = x n := hT x n
  let P (i : Fin 2) : V →L[ℂ] ℂ := EuclideanSpace.proj i
  let e (i : Fin 2) : V := EuclideanSpace.single i (1 : ℂ)
  let F := (P 0).smulRight (e 1)
  let B : X →L[ℂ] X := lp.mapCLM 2 (fun _ => F) (norm_nonneg F) (fun _ => le_rfl)
  have hb (x : X) (n : ℤ) : B x n = F (x n) := rfl
  let M : Submodule ℂ X := ⨅ n : ℤ, LinearMap.ker
    ((P 1) ∘L lp.evalCLM ℂ (fun _ : ℤ => V) 2 n).toLinearMap
  have hm (x : X) : x ∈ M ↔ ∀ n, P 1 (x n) = 0 := by
    unfold M
    rw [Submodule.mem_iInf]
    rfl
  refine ⟨T, B, M, hs, ?_, ?_, ?_, ?_⟩
  · have he : (M : Set X) = ⋂ n : ℤ, {x : X | P 1 (x n) = 0} := by
      ext x
      rw [Set.mem_iInter]
      exact hm x
    rw [he]
    exact isClosed_iInter fun n => isClosed_eq
      ((P 1) ∘L lp.evalCLM ℂ (fun _ : ℤ => V) 2 n).continuous continuous_const
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine (hm _).mpr fun n => ?_
      rw [← sub_add_cancel n 1, hs]
      exact (hm x).mp hx _
    · intro y hy
      let x : X := ⟨fun n => y (n + 1), memℓp_comp_equiv (Equiv.addRight (1 : ℤ)) y.memℓp⟩
      refine ⟨x, (hm _).mpr fun n => (hm _).mp hy (n+1), ?_⟩
      apply lp.ext
      funext n
      rw [← sub_add_cancel n 1, hs]
      rfl
  · apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext n
    change B (T x) n = T (B x) n
    rw [← sub_add_cancel n 1, hb, hs, hs, hb]
  · let x : X := lp.single 2 (0 : ℤ) (e 0)
    have h₀ : P 1 (e 0) = 0 := by
      change EuclideanSpace.single (0 : Fin 2) (1 : ℂ) 1 = 0
      simp
    refine ⟨x, (hm _).mpr ?_, ?_⟩
    · intro n
      by_cases h : n = 0
      · rw [h, show x 0 = e 0 from lp.single_apply_self .., h₀]
      rw [show x n = 0 from lp.single_apply_ne _ _ _ h, map_zero]
    · intro h
      have hv := (hm _).mp h 0
      rw [hb, show x 0 = e 0 from lp.single_apply_self ..] at hv
      change EuclideanSpace.single (0 : Fin 2) (1 : ℂ) 0 *
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ) 1 = 0 at hv
      simp at hv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- Existence of the actual bounded left shift, including both central identities. -/
theorem hamid_pearcy_operator (P : ℤ → H →L[ℂ] H) (θ : ℝ)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℝ (P n) ⊆ Set.Icc θ 1) :
    ∃ T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2,
      ∀ x (j : ℤ), T x (j - 1) =
        (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j) := by
  let D (j : ℤ) := if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)
  have hn (j) : ‖P j‖ ≤ 1 := by
    rw [CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one (hp j),
      le_algebraMap_iff_spectrum_le (IsSelfAdjoint.of_nonneg (hp j))]
    exact fun t ht => (hb _ ht).2
  have hd (j) : ‖D j‖ ≤ 1 := by
    unfold D
    split_ifs <;> first | exact hn _ | exact norm_one.le
  let X := lp (fun _ : ℤ => H) 2
  let R : X →L[ℂ] X := LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n + 1), memℓp_comp_equiv (Equiv.addRight (1 : ℤ)) x.memℓp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => by
        rw [one_mul]
        exact (norm_comp_equiv (Equiv.addRight (1 : ℤ)) x _ fun _ => rfl).le)
  refine ⟨R ∘L lp.mapCLM 2 D zero_le_one hd, fun x j => ?_⟩
  change D (j - 1 + 1) (x (j - 1 + 1)) = _
  rw [sub_add_cancel]

/-- The complex spectra used in the question imply the real tests in the
operator criterion. No spectral restriction at the other end is used. -/
theorem hamid_pearcy_complex (P : ℤ → H →L[ℂ] H)
    (T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2)
    (hT : ∀ x (j : ℤ), T x (j - 1) =
      (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℂ (P n) ⊆ Complex.ofReal '' Set.Icc θ 1)
    (hc : ∀ m n, Commute (P m) (P n))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (L x)))
    (hL : spectrum ℂ L = Complex.ofReal '' Set.Icc θ 1) : HasNHS T := by
  have hm (B : H →L[ℂ] H) (r : ℝ) : (r : ℂ) ∈ spectrum ℂ B ↔ r ∈ spectrum ℝ B := by
    rw [← Complex.coe_algebraMap, spectrum.algebraMap_mem_iff]
  have hb' (j) : spectrum ℝ (P j) ⊆ Set.Icc θ 1 := by
    intro r hr
    obtain ⟨s, hs, he⟩ := hb j ((hm _ _).mpr hr)
    rwa [← Complex.ofReal_injective he]
  have hL' : Set.Icc θ 1 ⊆ spectrum ℝ L := by
    intro r hr
    rw [← hm, hL]
    exact Set.mem_image_of_mem _ hr
  exact hamid_pearcy_problem_4_4 P T hT θ hθ hθ1 hp hb' hc L ht
    (hL' ⟨le_rfl, hθ1.le⟩) (hL' ⟨hθ1.le, le_rfl⟩)

end TI

#print axioms TI.onto_of_hyperinvariant
#print axioms TI.onto_not_hyperinvariant
#print axioms TI.hamid_pearcy_operator
#print axioms TI.hamid_pearcy_complex
