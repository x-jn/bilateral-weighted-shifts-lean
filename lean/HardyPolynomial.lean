module

public import HardyExtremal

@[expose] public section

/-!
# A coefficient certificate for noncyclicity

If the closed linear span of the orbit is proper, it misses the constant one.
A ball about one disjoint from that span therefore gives a positive lower
bound for the squared error of every polynomial multiple, written entirely
in Taylor coefficients.
-/

open scoped InnerProductSpace
noncomputable section
namespace TI.Hardy

section

variable {σ : ℕ → ℝ} {Z : H →L[ℂ] H}

private lemma constant_outside_orbit (hσ : SPlus σ) (hZ : IsZ σ Z)
    {e : H} (he : ∀ n : ℕ, coeff σ e n = if n = 0 then 1 else 0)
    (f : H) (hn : (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤) :
    e ∉ (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure := by
  let : CompleteSpace H := @IsClosed.completeSpace_coe _ _ _ _ positive_closed
  let N := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure
  have hc : IsClosed (N : Set H) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace N := @IsClosed.completeSpace_coe _ _ _ _ hc
  have hstable (n : ℕ) : N ≤ N.comap (Z ^ n).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (hc.preimage (Z ^ n).continuous)
    rintro _ ⟨k, rfl⟩
    have hmem : (Z ^ (n + k)) f ∈ N :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self (n + k)))
    rw [pow_add] at hmem
    exact hmem
  have hne : Nᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hn
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  intro hem
  apply hw₀
  apply Subtype.ext
  apply lp.ext
  funext j
  change w.val j = 0
  rcases lt_or_ge j 0 with hj | hj
  · exact (mem_positive _).mp w.property _ hj
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  have hmem : (Z ^ n) e ∈ N := hstable n hem
  have ho := (N.mem_orthogonal w).mp hw _ hmem
  rw [monomial_inner hσ hZ he] at ho
  exact (mul_eq_zero.mp ho).resolve_right (by exact_mod_cast (hσ.pos n).ne')

private lemma coeff_iterate (hZ : IsZ σ Z) (f : H) (j n : ℕ) :
    coeff σ ((Z ^ j) f) n = if j ≤ n then coeff σ f (n - j) else 0 := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change coeff σ (Z ((Z ^ j) f)) n = _
    cases n with
    | zero => simpa using (hZ ((Z ^ j) f)).1
    | succ n => rw [(hZ _).2, ih]; simp

private lemma polynomial_orbit (hZ : IsZ σ Z) (f : H) (p : Polynomial ℂ) :
    ∃ g ∈ Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f),
      ∀ n : ℕ, coeff σ g n =
        ∑ j ∈ Finset.range (n + 1), p.coeff j * coeff σ f (n - j) := by
  refine ⟨∑ j ∈ p.support, p.coeff j • (Z ^ j) f, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  intro n
  let X : H →ₗ[ℂ] ℂ :=
    { toFun := fun y => coeff σ y n
      map_add' := fun x y => add_div _ _ _
      map_smul' := fun c y => mul_div_assoc _ _ _ }
  change X (∑ j ∈ p.support, p.coeff j • (Z ^ j) f) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  change (∑ j ∈ p.support, p.coeff j * coeff σ ((Z ^ j) f) n) = _
  calc
    _ = ∑ j ∈ p.support ∩ Finset.range (n + 1), p.coeff j * coeff σ ((Z ^ j) f) n := by
      symm
      refine Finset.sum_subset (fun _ h => (Finset.mem_inter.mp h).1) ?_
      intro j hj hnot
      have hnj : ¬ j ≤ n := fun h =>
        hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_range.mpr (Nat.lt_succ_of_le h)⟩)
      rw [coeff_iterate hZ, ite_eq_right hnj, mul_zero]
    _ = ∑ j ∈ p.support ∩ Finset.range (n + 1), p.coeff j * coeff σ f (n - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hnj := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_inter.mp hj).2)
      rw [coeff_iterate hZ, ite_eq_left hnj]
    _ = _ := by
      refine Finset.sum_subset (fun _ h => (Finset.mem_inter.mp h).2) ?_
      intro j hj hnot
      have hj' : p.coeff j = 0 := by
        by_contra h
        exact hnot (Finset.mem_inter.mpr ⟨Polynomial.mem_support_iff.mpr h, hj⟩)
      rw [hj', zero_mul]

end

/-- A noncyclic vector has a uniform positive lower bound on the squared
weighted coefficient error when approximating the constant one by polynomial
multiples. The series converges for every complex polynomial. -/
theorem polynomial_gap {σ : ℕ → ℝ} (hσ : SPlus σ) {Z : H →L[ℂ] H}
    (hZ : IsZ σ Z) (f : H)
    (hn : (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Polynomial ℂ, ∃ r : ℝ, δ ≤ r ∧ HasSum
      (fun n : ℕ => ‖(if n = 0 then (1 : ℂ) else 0) -
        ∑ j ∈ Finset.range (n + 1), p.coeff j * coeff σ f (n - j)‖ ^ 2 * σ n ^ 2) r := by
  obtain ⟨e, he⟩ := exists_coeff hσ.pos (fun n => if n = 0 then 1 else 0)
    (summable_of_ne_finset_zero (s := {0}) (by
      intro n hn
      simp at hn
      simp [hn]))
  let N := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure
  have hc : IsClosed (N : Set H) := Submodule.isClosed_topologicalClosure _
  have hem : e ∈ (N : Set H)ᶜ := constant_outside_orbit hσ hZ he f hn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hc.isOpen_compl e hem
  refine ⟨ε ^ 2, pow_pos hε 2, fun p => ?_⟩
  obtain ⟨g, hg, hg'⟩ := polynomial_orbit hZ f p
  have hgN : g ∈ N := Submodule.le_topologicalClosure _ hg
  have hle : ε ≤ ‖e - g‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact le_of_not_gt fun h => hb (Metric.mem_ball.mpr h) hgN
  refine ⟨‖e - g‖ ^ 2, pow_le_pow_left₀ hε.le hle 2, ?_⟩
  refine (coeff_hasSum hσ.pos (e - g)).congr_fun fun n => ?_
  have h : coeff σ (e - g) n = coeff σ e n - coeff σ g n := sub_div _ _ _
  rw [h, he, hg']

end TI.Hardy

#print axioms TI.Hardy.polynomial_gap
