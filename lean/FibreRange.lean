module

public import Extensions

@[expose] public section

namespace TI.Scalar

/-- For a transitive operator algebra, the image of every nonzero vector's orbit
under a finite-rank operator is the entire range of that operator. -/
theorem finite_range_transitive {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] (S : Subalgebra 𝕜 (V →L[𝕜] V))
    (hS : ∀ u : V, u ≠ 0 → ∀ φ : V →L[𝕜] 𝕜, φ ≠ 0 → ∃ B ∈ S, φ (B u) ≠ 0)
    (F : V →L[𝕜] V) (hfin : FiniteDimensional 𝕜 (LinearMap.range (F : V →ₗ[𝕜] V)))
    (u : V) (hu : u ≠ 0) (v : V) (hv : v ∈ LinearMap.range (F : V →ₗ[𝕜] V)) :
    ∃ B ∈ S, F (B u) = v := by
  obtain ⟨x, rfl⟩ := hv
  let orbit : S →ₗ[𝕜] LinearMap.range (F : V →ₗ[𝕜] V) :=
    { toFun := fun B => F.rangeRestrict (B.val u)
      map_add' := fun B C => map_add F.rangeRestrict (B.val u) (C.val u)
      map_smul' := fun c B => map_smul F.rangeRestrict c (B.val u) }
  suffices F.rangeRestrict x ∈ LinearMap.range orbit by
    obtain ⟨B, hB⟩ := this
    exact ⟨B.val, B.property, congrArg Subtype.val hB⟩
  by_contra h
  obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_notMem h
  let φ := ℓ.toContinuousLinearMap.comp F.rangeRestrict
  have hφ : φ ≠ 0 := fun h0 => hℓ (congrArg (fun f : V →L[𝕜] 𝕜 => f x) h0)
  obtain ⟨B, hB, hne⟩ := hS u hu φ hφ
  exact hne (hker (LinearMap.mem_range_self orbit ⟨B, hB⟩))

end TI.Scalar

#print axioms TI.Scalar.finite_range_transitive
