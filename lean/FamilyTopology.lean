module

public import Countable

@[expose] public section

/-!
# Two topologies on the intersection of weighted sequence spaces

For the family in Remark 15, the real and integer parameters give the same
subspace and the same topology. Translation by one maps a subspace onto itself
exactly when every integer translation preserves it. The nonexistence theorem
for the real family remains an explicit external hypothesis.
-/

open Filter Topology
open scoped ENNReal
noncomputable section

namespace TI.Family

/-- Multiply each coordinate by its weight before taking the ordinary ℓ² norm. -/
def multiply (β p : ℝ) : (ℤ → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun x n := x n * (weight β p n : ℂ)
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _

/-- The common vector space of the two families of norms. -/
def space (β : ℝ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {x | ∀ p : ℝ, 1 ≤ p → Memℓp (E := fun _ : ℤ => ℂ) (multiply β p x) 2}
  zero_mem' p _ := by rw [map_zero]; exact (0 : Lp 2).memℓp
  add_mem' hx hy p hp := by rw [map_add]; exact (hx p hp).add (hy p hp)
  smul_mem' c _ hx p hp := by rw [map_smul]; exact (hx p hp).const_smul c

/-- Membership expressed using either the squared weights in the cited theorem
or the integer-indexed weights in Remark 15. -/
theorem space_iff (β : ℝ) (x : ℤ → ℂ) :
    (x ∈ space β ↔ ∀ p : ℝ, 1 ≤ p → Summable (term β p x)) ∧
    (x ∈ space β ↔ ∀ q : ℕ, 1 ≤ q → Summable (fun n => (‖x n‖ * weight β q n) ^ 2)) := by
  suffices h : x ∈ space β ↔ ∀ p : ℝ, 1 ≤ p → Summable (term β p x) from
    ⟨h, h.trans (intersection_iff β x)⟩
  change (∀ p : ℝ, 1 ≤ p → Memℓp (E := fun _ : ℤ => ℂ) (multiply β p x) 2) ↔ _
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have he : ∀ n, ‖multiply β p x n‖ ^ (2 : ℝ≥0∞).toReal = term β p x n := by
    intro n
    change ‖x n * (weight β p n : ℂ)‖ ^ _ = _
    rw [term_eq, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (weight_pos β p n).le]
  simp only [he]

/-- The copy of a sequence in one of the Hilbert spaces. -/
def component {β : ℝ} (x : space β) (p : {r : ℝ // 1 ≤ r}) : Lp 2 :=
  ⟨multiply β p x.val, x.property p p.property⟩

/-- The topology induced by all the norms with real index at least one. -/
@[instance_reducible] def realTopology (β : ℝ) : TopologicalSpace (space β) :=
  TopologicalSpace.induced (component (β := β)) inferInstance

/-- The topology induced by the positive-integer subfamily. -/
@[instance_reducible] def integerTopology (β : ℝ) : TopologicalSpace (space β) :=
  TopologicalSpace.induced (fun (x : space β) (q : {n : ℕ // 1 ≤ n}) =>
    component x ⟨q, by exact_mod_cast q.property⟩) inferInstance

/-- The intersection contains a nonzero sequence for every parameter β. -/
theorem space_ne_bot (β : ℝ) : space β ≠ ⊥ := by
  let x : ℤ → ℂ := fun n => if n = 0 then 1 else 0
  have hx : x ∈ space β := by
    apply (space_iff β x).1.mpr
    intro p _
    refine (hasSum_single (0 : ℤ) (f := term β p x) ?_).summable
    intro n hn
    simp [term, x, hn]
  intro h
  rw [h, Submodule.mem_bot] at hx
  simpa [x] using congrFun hx 0

variable {β : ℝ}

/-- The norm in each component is the weighted ℓ² norm. -/
theorem component_norm_sq (x : space β) (p : {r : ℝ // 1 ≤ r}) :
    ‖component x p‖ ^ 2 = ∑' n, term β p x.val n := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (component x p)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  refine h.trans (tsum_congr fun n => ?_)
  change ‖x.val n * (weight β p n : ℂ)‖ ^ 2 = _
  rw [term_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _ _).le]

private lemma bound (x y : space β) {p q : {r : ℝ // 1 ≤ r}} (hpq : p.val ≤ q.val) :
    ‖component x p - component y p‖ ≤ ‖component x q - component y q‖ := by
  refine lp.norm_mono (by norm_num) fun n => ?_
  have he (r : {t : ℝ // 1 ≤ t}) :
      ‖(component x r - component y r) n‖ = ‖x.val n - y.val n‖ * weight β r n := by
    change ‖x.val n * (weight β r n : ℂ) - y.val n * (weight β r n : ℂ)‖ = _
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _ _).le]
  rw [he, he]
  exact mul_le_mul_of_nonneg_left (weight_mono _ hpq _) (norm_nonneg _)

/-- Positive integer parameters generate precisely the topology of the full family.
The proof compares convergence of arbitrary filters in the two products. -/
theorem topology_eq (β : ℝ) : realTopology β = integerTopology β := by
  refine TopologicalSpace.ext_nhds fun x => ?_
  have he (F : Filter (space β)) :
      F ≤ @nhds _ (realTopology β) x ↔ F ≤ @nhds _ (integerTopology β) x := by
    simp only [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
    constructor
    · intro h q
      exact h ⟨q, by exact_mod_cast q.property⟩
    · intro h p
      obtain ⟨q,hq⟩ := exists_nat_ge p.val
      have hq' : 1 ≤ q := by exact_mod_cast p.property.trans hq
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun y => bound y x hq)
        (tendsto_iff_norm_sub_tendsto_zero.mp (h ⟨q, hq'⟩))
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

/-- In particular the same subspaces are closed for the two families of norms. -/
theorem isClosed_iff (M : Submodule ℂ (space β)) :
    @IsClosed _ (realTopology β) (M : Set (space β)) ↔
      @IsClosed _ (integerTopology β) (M : Set (space β)) := by
  rw [topology_eq]

/-- The map into the countable product of Hilbert spaces. -/
def integerMap (β : ℝ) : space β →ₗ[ℂ] ({q : ℕ // 1 ≤ q} → Lp 2) where
  toFun x q := component x ⟨q, by exact_mod_cast q.property⟩
  map_add' x y := funext fun q => lp.ext (map_add (multiply β q) x.val y.val)
  map_smul' c x := funext fun q => lp.ext (map_smul (multiply β q) c x.val)

/-- The range consists of families whose values agree after removing the weights.
This is a closed condition on the product. -/
theorem integerMap_closedEmbedding (β : ℝ) :
    @IsClosedEmbedding _ _ (integerTopology β) _ (integerMap β) := by
  let _ : TopologicalSpace (space β) := integerTopology β
  let I := {q : ℕ // 1 ≤ q}
  let o : I := ⟨1, le_rfl⟩
  let d (q : I) (n : ℤ) (u : I → Lp 2) := u q n / (weight β q n : ℂ)
  have hw (q : I) (n : ℤ) : (weight β q n : ℂ) ≠ 0 := by
    exact_mod_cast (weight_pos _ _ _).ne'
  have he (q : I) (n : ℤ) (x : space β) : d q n (integerMap β x) = x.val n :=
    mul_div_cancel_right₀ _ (hw q n)
  refine ⟨⟨⟨rfl⟩, fun x y h => Subtype.ext (funext fun n => ?_)⟩, ?_⟩
  · rw [← he o n x, h, he]
  have hr : Set.range (integerMap β) = {u | ∀ q n, d q n u = d o n u} := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩ q n
      rw [he, he]
    intro hu
    let x := fun n => d o n u
    have hq (q : I) (n : ℤ) : u q n = x n * (weight β q n : ℂ) :=
      (div_eq_iff (hw q n)).mp (hu q n)
    have hx : x ∈ space β := by
      apply (space_iff β x).2.mpr
      intro q h
      have hs := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (u ⟨q, h⟩).memℓp
      refine hs.congr fun n => ?_
      rw [hq, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (weight_pos _ _ _).le]
    exact ⟨⟨x, hx⟩, funext fun q => lp.ext (funext fun n => (hq q n).symm)⟩
  have hc (q : I) (n : ℤ) : Continuous (d q n) :=
    (((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous).comp (continuous_apply q)).div_const _
  rw [hr]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun q => isClosed_iInter fun n => isClosed_eq (hc q n) (hc o n)

/-- The common topology makes the intersection a complex Fréchet space. -/
theorem frechet (β : ℝ) :
    let _ : TopologicalSpace (space β) := integerTopology β
    IsTopologicalAddGroup (space β) ∧ ContinuousSMul ℂ (space β) ∧
      LocallyConvexSpace ℝ (space β) ∧ TopologicalSpace.IsCompletelyMetrizableSpace (space β) := by
  let _ : TopologicalSpace (space β) := integerTopology β
  exact ⟨isTopologicalAddGroup_induced (integerMap β), continuousSMul_induced (integerMap β),
    LocallyConvexSpace.induced ((integerMap β).restrictScalars ℝ),
    (integerMap_closedEmbedding β).IsCompletelyMetrizableSpace⟩

private lemma shift_action (hβ : 1 / 2 < β) (hβ' : β < 1) (p : {r : ℝ // 1 ≤ r}) :
    ∃ T : ℤ → Lp 2 →L[ℂ] Lp 2, ∀ k (x : space β),
      (fun n => T k (component x p) n) = multiply β p (fun n => x.val (n - k)) := by
  obtain ⟨T, hT, _⟩ := individual hβ hβ' p.property
  refine ⟨T, fun k x => funext fun n => ?_⟩
  have hw : ∀ j, (weight β p j : ℂ) ≠ 0 := fun j => by exact_mod_cast (weight_pos β p j).ne'
  rw [(div_eq_iff (hw n)).mp (hT k (component x p) n)]
  change x.val (n - k) * (weight β p (n - k) : ℂ) / (weight β p (n - k) : ℂ) *
    (weight β p n : ℂ) = x.val (n - k) * (weight β p n : ℂ)
  rw [mul_div_cancel_right₀ _ (hw _)]

/-- Every integer translation acts linearly on the intersection. -/
def shift (hβ : 1 / 2 < β) (hβ' : β < 1) (k : ℤ) : space β →ₗ[ℂ] space β where
  toFun x := ⟨fun n => x.val (n - k), by
    intro p hp
    obtain ⟨T, hT⟩ := shift_action hβ hβ' ⟨p, hp⟩
    rw [← hT k x]
    exact (T k (component x ⟨p, hp⟩)).memℓp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The action is the usual translation on unweighted entries. -/
theorem shift_apply (hβ : 1 / 2 < β) (hβ' : β < 1) (k : ℤ) (x : space β) (n : ℤ) :
    (shift hβ hβ' k x).val n = x.val (n - k) := rfl

/-- The integer translations are continuous in the common topology. -/
theorem continuous_shift (hβ : 1 / 2 < β) (hβ' : β < 1) (k : ℤ) :
    Continuous[integerTopology β, integerTopology β] (shift hβ hβ' k) := by
  rw [← topology_eq]
  let _ : TopologicalSpace (space β) := realTopology β
  have hc : Continuous[realTopology β, inferInstance] (component (β := β)) := continuous_induced_dom
  apply continuous_induced_rng.mpr
  refine continuous_pi fun p => ?_
  obtain ⟨T, hT⟩ := shift_action hβ hβ' p
  apply ((T k).continuous.comp ((continuous_apply p).comp hc)).congr
  intro x
  exact lp.ext (hT k x)

private lemma shift_zero (hβ : 1 / 2 < β) (hβ' : β < 1) (x : space β) :
    shift hβ hβ' 0 x = x := by
  apply Subtype.ext
  funext n
  exact congrArg x.val (sub_zero n)

private lemma shift_add (hβ : 1 / 2 < β) (hβ' : β < 1) (k l : ℤ) (x : space β) :
    shift hβ hβ' k (shift hβ hβ' l x) = shift hβ hβ' (k + l) x := by
  apply Subtype.ext
  funext n
  exact congrArg x.val (sub_sub n k l)

/-- The convention `SM = M` used by Esterle and Volberg is equivalent to invariance
under all integer translations. -/
theorem translation_iff (hβ : 1 / 2 < β) (hβ' : β < 1) (M : Submodule ℂ (space β)) :
    shift hβ hβ' 1 '' (M : Set (space β)) = M ↔
      ∀ k : ℤ, ∀ x ∈ M, shift hβ hβ' k x ∈ M := by
  constructor
  · intro h k
    induction k using Int.induction_on with
    | zero =>
      intro x hx
      rwa [shift_zero]
    | succ k ih =>
      intro x hx
      change shift hβ hβ' (↑k + 1) x ∈ (M : Set (space β))
      rw [← h]
      exact ⟨_, ih x hx, by rw [shift_add, add_comm]⟩
    | pred k ih =>
      intro x hx
      have hy : shift hβ hβ' (-(k : ℤ)) x ∈ (M : Set (space β)) := ih x hx
      rw [← h] at hy
      obtain ⟨y, hy, he⟩ := hy
      have he' := congrArg (shift hβ hβ' (-1)) he
      rw [shift_add, neg_add_cancel, shift_zero, shift_add, add_comm, ← sub_eq_add_neg] at he'
      rwa [← he']
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact h 1 x hx
    · intro x hx
      exact ⟨_, h (-1) x hx, by rw [shift_add, add_neg_cancel, shift_zero]⟩

/-- The assertion for Eβ in Esterle and Volberg (2002), Theorem 6.1, pp. 216–217,
as an external hypothesis for the family indexed by real numbers. -/
def EV61 : Prop :=
  ∀ (β : ℝ) (hβ : 1 / 2 < β) (hβ' : β < 1) (M : Submodule ℂ (space β)),
    @IsClosed _ (realTopology β) (M : Set (space β)) →
    shift hβ hβ' 1 '' (M : Set (space β)) = M → M = ⊥ ∨ M = ⊤

/-- Remark 15. Given the result for Eβ, the countable intersection with its
integer-indexed topology has no nontrivial closed translation-invariant subspace. -/
theorem countable_of_EV61 (ev : EV61) (hβ : 1 / 2 < β) (hβ' : β < 1)
    (M : Submodule ℂ (space β)) (hM : @IsClosed _ (integerTopology β) (M : Set (space β)))
    (hi : ∀ k : ℤ, ∀ x ∈ M, shift hβ hβ' k x ∈ M) : M = ⊥ ∨ M = ⊤ :=
  ev β hβ hβ' M ((isClosed_iff M).mpr hM) ((translation_iff hβ hβ' M).mpr hi)

end TI.Family

#print axioms TI.Family.space_iff
#print axioms TI.Family.space_ne_bot
#print axioms TI.Family.component_norm_sq
#print axioms TI.Family.topology_eq
#print axioms TI.Family.isClosed_iff
#print axioms TI.Family.integerMap_closedEmbedding
#print axioms TI.Family.frechet
#print axioms TI.Family.shift_apply
#print axioms TI.Family.continuous_shift
#print axioms TI.Family.translation_iff
#print axioms TI.Family.countable_of_EV61
