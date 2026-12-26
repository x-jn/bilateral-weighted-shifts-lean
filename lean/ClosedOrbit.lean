module

public import Mathlib

@[expose] public section

/-!
# Division in a singly generated subspace

If Z - aI is a closed map, adjoining the line through the generator
to the image of its closed orbit span still gives a closed space.
This yields division whenever evaluation at a is nonzero on the generator.
-/

noncomputable section
namespace TI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem orbit_invariant (Z : E →L[ℂ] E) (f : E) :
    let M := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure
    ∀ x ∈ M, Z x ∈ M := by
  intro M
  suffices M ≤ M.comap Z.toLinearMap from fun _ hx => this hx
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage Z.continuous)
  rintro _ ⟨n, rfl⟩
  change Z ((Z ^ n) f) ∈ M
  have hv : (Z ^ (n + 1)) f ∈ M :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n+1, rfl⟩)
  rw [pow_succ'] at hv
  exact hv

/-- Division follows from the closed-map property and a nonvanishing
eigenfunctional for the transpose. -/
theorem orbit_division (Z : E →L[ℂ] E) (f : E) (a : ℂ)
    (hc : IsClosedMap (Z - a • (1 : E →L[ℂ] E))) (V : E →ₗ[ℂ] ℂ)
    (hV : ∀ y, V (Z y) = a * V y) (hf : V f ≠ 0) :
    let M := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure
    ∀ x ∈ M, V x = 0 → ∃ y ∈ M, Z y - a • y = x := by
  intro M x hx hx₀
  let D := Z - a • (1 : E →L[ℂ] E)
  let N := M.map D.toLinearMap ⊔ Submodule.span ℂ {f}
  have hMc : IsClosed (M : Set E) := Submodule.isClosed_topologicalClosure _
  have hNc : IsClosed (N : Set E) := Submodule.isClosed_sup_finiteDimensional _ _ (hc _ hMc)
  have hpow (n : ℕ) : (Z ^ n) f ∈ M :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  have hle : M ≤ N := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hNc
    rintro _ ⟨n, rfl⟩
    change (Z ^ n) f ∈ N
    induction n with
    | zero =>
      have h : f ∈ Submodule.span ℂ ({f} : Set E) := Submodule.subset_span rfl
      rw [pow_zero]
      exact (show Submodule.span ℂ ({f} : Set E) ≤ N from le_sup_right) h
    | succ n ih =>
      rw [pow_succ']
      change Z ((Z ^ n) f) ∈ N
      have hy : Z ((Z ^ n) f) - a • (Z ^ n) f ∈ N :=
        (show M.map D.toLinearMap ≤ N from le_sup_left) ⟨_, hpow n, rfl⟩
      simpa only [sub_add_cancel] using N.add_mem hy (N.smul_mem a ih)
  obtain ⟨_, ⟨y, hy, rfl⟩, _, hv, he⟩ := Submodule.mem_sup.mp (hle hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  change Z y - a • y + c • f = x at he
  have hz := congrArg V he
  rw [map_add, map_sub, hV, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    sub_self, zero_add, hx₀] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_right hf
  exact ⟨y, hy, by simpa [hzero] using he⟩

end TI

#print axioms TI.orbit_invariant
#print axioms TI.orbit_division
