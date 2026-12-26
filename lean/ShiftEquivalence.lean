module

public import ShiftModels

@[expose] public section

/-!
# Transport of the whole family in Hamid and Pearcy's Definition 2.2
-/

open Filter Topology
noncomputable section
namespace TI

/-- Pull back all the spaces by the same intertwiner. -/
theorem hyperinvariant_chain_of_intertwining {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] E) (S : F →L[ℂ] F) (J : E →L[ℂ] F) (D : F →L[ℂ] E)
    (hd : ∀ x, D (J x) = x) (hj : ∀ x, J (D x) = x)
    (h : ∀ x, J (T x) = S (J x)) (I : Set ℝ) (M : ℝ → Submodule ℂ F)
    (ho : StrictMonoOn M I)
    (hs : ∀ r ∈ I, IsClosed (M r : Set F) ∧ M r ≠ ⊥ ∧ M r ≠ ⊤ ∧
      ∀ C : F →L[ℂ] F, C ∘L S = S ∘L C → ∀ x ∈ M r, C x ∈ M r) :
    ∃ N : ℝ → Submodule ℂ E, StrictMonoOn N I ∧
      ∀ r ∈ I, IsClosed (N r : Set E) ∧ N r ≠ ⊥ ∧ N r ≠ ⊤ ∧
        ∀ C : E →L[ℂ] E, C ∘L T = T ∘L C → ∀ x ∈ N r, C x ∈ N r := by
  let N := fun r => (M r).comap J.toLinearMap
  have hm (r x) : x ∈ N r ↔ J x ∈ M r := Iff.rfl
  refine ⟨N, ?_, ?_⟩
  · intro s hs' t ht' hst
    have hw := ho hs' ht' hst
    refine lt_of_le_not_ge (fun x hx => (hm _ _).mpr (hw.le ((hm _ _).mp hx))) ?_
    intro hle
    apply hw.not_ge
    intro y hy
    have hv : D y ∈ N t := (hm _ _).mpr (by rwa [hj])
    simpa only [hj] using (hm _ _).mp (hle hv)
  intro r hr
  obtain ⟨hc, hb, hp, hi⟩ := hs r hr
  refine ⟨hc.preimage J.continuous, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, hy0⟩ := (M r).ne_bot_iff.mp hb
    refine (N r).ne_bot_iff.mpr ⟨D y, (hm _ _).mpr (by rwa [hj]), ?_⟩
    intro h0
    apply hy0
    rw [← hj y, h0, map_zero]
  · intro he
    apply hp
    rw [eq_top_iff]
    intro y _
    have hy : D y ∈ N r := by rw [he]; exact Submodule.mem_top
    simpa only [hj] using (hm _ _).mp hy
  · intro B hB x hx
    have hD (y : F) : D (S y) = T (D y) := by
      have ht := h (D y)
      rw [hj] at ht
      rw [← ht, hd]
    have hc' : (J ∘L B ∘L D) ∘L S = S ∘L (J ∘L B ∘L D) := by
      apply ContinuousLinearMap.ext
      intro y
      change J (B (D (S y))) = S (J (B (D y)))
      rw [hD, comm_apply hB, h]
    apply (hm _ _).mpr
    have ht := hi _ hc' _ ((hm _ _).mp hx)
    change J (B (D (J x))) ∈ M r at ht
    rwa [hd] at ht

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- The complex spectra and arbitrary unitarily equivalent representative of
the original problem. Only the negative tail is needed. -/
theorem hamid_pearcy_unitary_chain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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
      ∀ r ∈ Set.Ioo θ 1, IsClosed (M r : Set E) ∧ M r ≠ ⊥ ∧ M r ≠ ⊤ ∧
        ∀ C : E →L[ℂ] E, C ∘L S = S ∘L C → ∀ x ∈ M r, C x ∈ M r := by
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
  obtain ⟨M, ho, hs⟩ := hamid_pearcy_chain P T hT θ hθ hθ1 hp hb' hc L ht hL'
  exact hyperinvariant_chain_of_intertwining S T U.toContinuousLinearEquiv.toContinuousLinearMap
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap U.symm_apply_apply U.apply_symm_apply hU
    _ M ho hs

end TI
