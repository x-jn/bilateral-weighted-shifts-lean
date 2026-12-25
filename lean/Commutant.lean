module

public import TranslationInvariant

@[expose] public section

/-!
# Two-sided invariance and hyperinvariance of a scalar shift

Conjugating a commutant element by diagonal circle isometries separates
its matrix diagonals. On a two-sided invariant subspace each Fourier
coefficient belongs to that subspace. Scalar Fourier uniqueness in the
quotient then gives hyperinvariance.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace TI

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Multiplication of each coordinate `n` by the circle character of order `n`. -/
def modulation (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : UnitAddCircle) : Lp p →L[ℂ] Lp p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ AddCircle.fourier n t * x n,
        x.memℓp.mono' (fun n ↦ by simp)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        exact mul_add _ _ _
      map_smul' := by
        intro z x
        apply lp.ext
        funext n
        exact mul_left_comm (AddCircle.fourier n t) z (x n) }
    1 (fun x ↦ by
      rw [one_mul]
      apply lp.norm_mono p_ne_zero
      intro n
      change ‖AddCircle.fourier n t * x n‖ ≤ ‖x n‖
      simp)

lemma modulation_apply (t : UnitAddCircle) (x : Lp p) (n : ℤ) :
    modulation p t x n = AddCircle.fourier n t * x n := rfl

lemma modulation_contracts (t : UnitAddCircle) (x : Lp p) :
    ‖modulation p t x‖ ≤ ‖x‖ :=
  lp.norm_mono p_ne_zero (fun n ↦ by simp [modulation_apply])

lemma continuous_modulation (hp : p ≠ ⊤) (x : Lp p) :
    Continuous (fun t ↦ modulation p t x) := by
  let u (s : Finset ℤ) : Lp p := ∑ n ∈ s, lp.single p n (x n)
  have hu : Tendsto u atTop (𝓝 x) := lp.hasSum_single hp x
  have h : TendstoUniformly (fun s t ↦ modulation p t (u s)) (fun t ↦ modulation p t x)
      atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with s hs t
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (modulation_contracts _ _).trans_lt (by rwa [dist_eq_norm] at hs)
  apply h.continuous
  apply Eventually.frequently
  refine Eventually.of_forall fun s ↦ ?_
  have hsingle (t : UnitAddCircle) (n : ℤ) :
      modulation p t (lp.single p n (x n)) =
        AddCircle.fourier n t • lp.single p n (x n) := by
    apply lp.ext
    funext j
    rw [modulation_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = n
    · rw [hj]
    · simp [lp.single_apply, hj]
  simp only [u, map_sum, hsingle]
  exact continuous_finsetSum _ fun n _ ↦ (AddCircle.fourier n).continuous.smul continuous_const

lemma continuous_modulation_apply (hp : p ≠ ⊤) {F : UnitAddCircle → Lp p} (hF : Continuous F) :
    Continuous (fun t ↦ modulation p t (F t)) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  have h : Tendsto (fun t ↦ modulation p t (F t - F a)) (𝓝 a) (𝓝 0) :=
    squeeze_zero_norm (fun t ↦ modulation_contracts _ _)
      (tendsto_iff_norm_sub_tendsto_zero.mp (hF.tendsto a))
  simpa only [ContinuousAt, map_sub, sub_add_cancel, zero_add] using
    h.add ((continuous_modulation hp (F a)).tendsto a)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E]

/-- Fourier coefficients commute with bounded linear maps. -/
lemma map_circle_coeff {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {F : UnitAddCircle → E} (hF : Continuous F)
    (L : E →L[ℂ] G) (k : ℤ) :
    L (AddCircle.fourierCoeff F k) = AddCircle.fourierCoeff (fun t ↦ L (F t)) k := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  let _ := NormedSpace.restrictScalars ℝ ℂ G
  have hint : Integrable (fun t ↦ AddCircle.fourier (-k) t • F t) AddCircle.haarAddCircle :=
    ((AddCircle.fourier (-k)).continuous.smul hF).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [AddCircle.fourierCoeff, ← L.integral_comp_comm hint]
  simp only [map_smul, AddCircle.fourierCoeff]

/-- Scalar Fourier uniqueness after separation in the quotient by a closed subspace. -/
lemma mem_of_circle_coeff_mem {F : UnitAddCircle → E} (hF : Continuous F)
    (M : Submodule ℂ E) (hM : IsClosed (M : Set E))
    (h : ∀ k, AddCircle.fourierCoeff F k ∈ M) (t : UnitAddCircle) : F t ∈ M := by
  by_contra ht
  have hn : M.mkQL (F t) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero M).mp ht
  obtain ⟨φ,hφ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
  let L := φ.comp M.mkQL
  let G : C(UnitAddCircle, ℂ) := ⟨fun t ↦ L (F t), L.continuous.comp hF⟩
  have hz : AddCircle.fourierCoeff G = 0 := by
    funext k
    change AddCircle.fourierCoeff (fun t ↦ L (F t)) k = 0
    rw [← map_circle_coeff hF]
    have hm : M.mkQL (AddCircle.fourierCoeff F k) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr (h k)
    exact (congrArg φ hm).trans (map_zero _)
  have hs : Summable (AddCircle.fourierCoeff G) := hz.symm ▸ summable_zero
  have he := (AddCircle.hasSum_fourier_series_apply_of_summable hs t).tsum_eq
  apply hφ
  change G t = 0
  simpa [hz] using he.symm

/-- Coordinatewise Fourier synthesis in the topology of pointwise norm convergence.
Every basic neighbourhood tests just a finite set of arguments, so it suffices
to work in the Banach space of tuples indexed by that set. -/
lemma pointwise_closure_of_fourier {ι : Type*} (P : Submodule ℂ (ι → E))
    (F : UnitAddCircle → ι → E) (hF : ∀ i, Continuous (fun t ↦ F t i))
    (hc : ∀ k, (fun i ↦ AddCircle.fourierCoeff (fun t ↦ F t i) k) ∈ P)
    (t : UnitAddCircle) : F t ∈ closure (P : Set (ι → E)) := by
  refine mem_closure_iff.mpr fun O hO ht ↦ ?_
  obtain ⟨I,U,hU,hsub⟩ := isOpen_pi_iff.mp hO (F t) ht
  let R : (ι → E) →ₗ[ℂ] (I → E) := LinearMap.pi (fun i ↦ LinearMap.proj i.val)
  let G (t : UnitAddCircle) := R (F t)
  have hG : Continuous G := continuous_pi (fun i ↦ hF i.val)
  have hg (k : ℤ) : AddCircle.fourierCoeff G k ∈ (P.map R).topologicalClosure := by
    apply (P.map R).le_topologicalClosure
    refine Submodule.mem_map.mpr ⟨_, hc k, ?_⟩
    funext i
    exact (map_circle_coeff hG (ContinuousLinearMap.proj i) k).symm
  have hm : G t ∈ closure (P.map R : Set (I → E)) :=
    mem_of_circle_coeff_mem hG _ (P.map R).isClosed_topologicalClosure hg t
  let V := {g : I → E | ∀ i : I, g i ∈ U i.val}
  have hV : IsOpen V := by
    unfold V
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i ↦ (hU i.val i.property).1.preimage (continuous_apply i))
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hm V hV (fun i ↦ (hU i.val i.property).2)
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz'
  exact ⟨w, hsub (fun i hi ↦ hz ⟨i,hi⟩), hw⟩

end

lemma continuous_conjugated_orbit (hp : p ≠ ⊤) (B : Lp p →L[ℂ] Lp p) (x : Lp p) :
    Continuous (fun t ↦ modulation p t (B (modulation p (-t) x))) :=
  continuous_modulation_apply hp (B.continuous.comp ((continuous_modulation hp x).comp continuous_neg))

/-- Coordinate `n` of the `k`th Fourier coefficient uses just the entry `(n,n-k)`. -/
lemma modulation_coeff (hp : p ≠ ⊤) (B : Lp p →L[ℂ] Lp p) (x : Lp p) (n k : ℤ) :
    (AddCircle.fourierCoeff (fun t ↦ modulation p t (B (modulation p (-t) x))) k) n =
      x (n - k) * ent B n (n - k) := by
  let F (t : UnitAddCircle) := modulation p t (B (modulation p (-t) x))
  let L := lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) p n
  change L (AddCircle.fourierCoeff F k) = _
  rw [map_circle_coeff (continuous_conjugated_orbit hp B x)]
  suffices he : AddCircle.fourierCoeff (fun t ↦ L (F t)) =
      (fun j ↦ x (n - j) * ent B n (n - j)) from congrFun he k
  refine AddCircle.fourierCoeff_eq_of_hasSum fun t ↦ ?_
  have h := (apply_hasSum hp B (modulation p (-t) x) n).mul_left (AddCircle.fourier n t)
  refine ((Equiv.subLeft n).hasSum_iff.mpr h).congr_fun fun j ↦ ?_
  symm
  change AddCircle.fourier n t * (modulation p (-t) x (n-j) * ent B n (n-j)) = _
  rw [modulation_apply, show AddCircle.fourier (n-j) (-t) = AddCircle.fourier (-(n-j)) t by
    rw [AddCircle.fourier_apply, AddCircle.fourier_apply, smul_neg, neg_smul], ← mul_assoc, ← mul_assoc, ← AddCircle.fourier_add,
    show n + -(n-j) = j by abel, smul_eq_mul, mul_assoc]

/-- In the coordinates `x n / u n`, the bilateral orbit inside `M` consists
of ordinary integer translates, even if the ambient inverse is unbounded. -/
lemma exists_normalized_translate {a u : ℤ → ℂ} (ha : ∀ n, a n ≠ 0)
    (hu : ∀ n, u (n + 1) = a n * u n) {T : Lp p →L[ℂ] Lp p}
    (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n)
    (M : Submodule ℂ (Lp p)) (hinv : T '' (M : Set (Lp p)) = M)
    (x : Lp p) (hx : x ∈ M) (k : ℤ) :
    ∃ y ∈ M, ∀ j : ℤ, y (j + k) / u (j + k) = x j / u j := by
  have step (z : Lp p) (i : ℤ) : T z (i + 1) / u (i + 1) = z i / u i := by
    rw [hT, hu, mul_div_mul_left _ _ (ha i)]
  induction k using Int.induction_on with
  | zero => exact ⟨x,hx,fun j ↦ by simp⟩
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨T y, show T y ∈ (M : Set (Lp p)) from hinv ▸ Set.mem_image_of_mem T hy, ?_⟩
    intro j
    rw [← add_assoc, step, he]
  | pred k ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨z,hz,rfl⟩ := (show y ∈ T '' (M : Set (Lp p)) by rwa [hinv])
    refine ⟨z,hz,fun j ↦ ?_⟩
    rw [← step, show j + (-(k : ℤ) - 1) + 1 = j + -(k : ℤ) by abel, he]

lemma modulation_zero (z : Lp p) : modulation p 0 z = z := by
  apply lp.ext
  funext n
  rw [modulation_apply, AddCircle.fourier_eval_zero, one_mul]

lemma invertible_coeff_ne_zero (a : ℤ → ℂ) (T : Lp p ≃L[ℂ] Lp p)
    (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n) (n : ℤ) : a n ≠ 0 := by
  intro hn
  have h := T_single a T.toContinuousLinearMap hT n
  rw [hn, zero_smul] at h
  have h' := T.injective (h.trans (map_zero T).symm)
  simpa using congrArg (fun z : Lp p ↦ z n) h'

/-- Each diagonal of a commuting operator is a scalar multiple of translation
in the normalized coordinates. -/
lemma modulation_coeff_as_translate (hp : p ≠ ⊤) {a u : ℤ → ℂ}
    (ha : ∀ n, a n ≠ 0) (hu₀ : ∀ n, u n ≠ 0) (hu : ∀ n, u (n + 1) = a n * u n)
    {T B : Lp p →L[ℂ] Lp p} (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n)
    (hB : B ∘L T = T ∘L B) (k : ℤ) (x y : Lp p)
    (he : ∀ j : ℤ, y (j + k) / u (j + k) = x j / u j) :
    AddCircle.fourierCoeff (fun t ↦ modulation p t (B (modulation p (-t) x))) k =
      (ent B k 0 * u 0 / u k) • y := by
  have hdiag (k j : ℤ) :
      ent B (j + k) j * u j / u (j + k) = ent B k 0 * u 0 / u k := by
    refine diag_const (fun n j ↦ ent B n j * u j / u n) ?_ k j
    intro n i
    simp only [hu]
    rw [mul_left_comm (ent B _ _) (a i), ← mul_assoc, ent_comm a T B hT hB,
      mul_assoc, mul_div_mul_left _ _ (ha n)]
  apply lp.ext
  funext n
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, n = j + k := ⟨n-k,by abel⟩
  rw [modulation_coeff hp, add_sub_cancel_right, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← hdiag k j]
  have e := (div_eq_div_iff (hu₀ (j+k)) (hu₀ j)).mp (he j)
  rw [div_mul_eq_mul_div, eq_div_iff (hu₀ (j+k))]
  linear_combination -ent B (j+k) j * e

/-- A closed subspace mapped onto itself by an injective scalar shift is
invariant under every member of its commutant. -/
theorem hyperinvariant_of_shift_onto (hp : p ≠ ⊤) (a : ℤ → ℂ) (ha : ∀ n, a n ≠ 0)
    (T : Lp p →L[ℂ] Lp p) (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n)
    (M : Submodule ℂ (Lp p)) (hM : IsClosed (M : Set (Lp p)))
    (hinv : T '' (M : Set (Lp p)) = M)
    (B : Lp p →L[ℂ] Lp p) (hB : B ∘L T = T ∘L B) (x : Lp p) (hx : x ∈ M) : B x ∈ M := by
  obtain ⟨u, hu₀, hu⟩ := exists_u a ha
  let F (t : UnitAddCircle) := modulation p t (B (modulation p (-t) x))
  have hcoeff (k : ℤ) : AddCircle.fourierCoeff F k ∈ M := by
    obtain ⟨y,hy,he⟩ := exists_normalized_translate ha hu hT M hinv x hx k
    unfold F
    rw [modulation_coeff_as_translate hp ha hu₀ hu hT hB k x y he]
    exact M.smul_mem _ hy
  simpa only [F, neg_zero, modulation_zero] using
    mem_of_circle_coeff_mem (continuous_conjugated_orbit hp B x) M hM hcoeff 0

/-- For an invertible bilateral scalar shift, two-sided invariance of any
closed subspace is equivalent to invariance under the full commutant. -/
theorem shift_onto_iff_hyperinvariant (hp : p ≠ ⊤) (a : ℤ → ℂ) (T : Lp p ≃L[ℂ] Lp p)
    (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n)
    (M : Submodule ℂ (Lp p)) (hM : IsClosed (M : Set (Lp p))) :
    T '' (M : Set (Lp p)) = M ↔
    ∀ B : Lp p →L[ℂ] Lp p, B ∘L T.toContinuousLinearMap = T.toContinuousLinearMap ∘L B →
      ∀ x ∈ M, B x ∈ M := by
  constructor
  · exact hyperinvariant_of_shift_onto hp a (invertible_coeff_ne_zero a T hT)
      T.toContinuousLinearMap hT M hM
  · intro h
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (h T.toContinuousLinearMap rfl)) ?_
    have hc : T.symm.toContinuousLinearMap ∘L T.toContinuousLinearMap =
        T.toContinuousLinearMap ∘L T.symm.toContinuousLinearMap := by
      ext1 z
      exact (T.symm_apply_apply z).trans (T.apply_symm_apply z).symm
    intro x hx
    exact ⟨T.symm x, h _ hc x hx, T.apply_symm_apply x⟩

/-- The commutant of an invertible scalar shift is exactly the strong operator
closure of its Laurent polynomials. The product space of functions carries
the topology of pointwise norm convergence. -/
theorem commutes_iff_mem_laurent_closure (hp : p ≠ ⊤) (a : ℤ → ℂ)
    (T : Lp p ≃L[ℂ] Lp p) (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n)
    (B : Lp p →L[ℂ] Lp p) :
    B ∘L T.toContinuousLinearMap = T.toContinuousLinearMap ∘L B ↔
    (fun x ↦ B x) ∈ closure
      (Submodule.span ℂ (Set.range (fun k : ℤ ↦ fun x ↦ (T ^ k) x)) : Set (Lp p → Lp p)) := by
  let P := Submodule.span ℂ (Set.range (fun k : ℤ ↦ fun x ↦ (T ^ k) x))
  constructor
  · intro hB
    have ha := invertible_coeff_ne_zero a T hT
    obtain ⟨u,hu₀,hu⟩ := exists_u a ha
    let F (t : UnitAddCircle) (x : Lp p) := modulation p t (B (modulation p (-t) x))
    have hpow (x : Lp p) (k j : ℤ) : (T ^ k) x (j+k) / u (j+k) = x j / u j := by
      let β (i l : ℤ) := (T ^ l) x i / u i
      have h (i l : ℤ) : β (i+1) (l+1) = β i l := by
        have he : (T ^ (l+1)) x = T ((T ^ l) x) := by
          rw [add_comm, zpow_add, zpow_one]
          rfl
        unfold β
        rw [he, hT, hu, mul_div_mul_left _ _ (ha i)]
      have hh := diag_const β h j k
      unfold β at hh
      rw [add_comm, zpow_zero] at hh
      exact hh
    have hc (k : ℤ) : (fun x ↦ AddCircle.fourierCoeff (fun t ↦ F t x) k) ∈ P := by
      have he (x : Lp p) : AddCircle.fourierCoeff (fun t ↦ F t x) k =
          (ent B k 0 * u 0 / u k) • (T ^ k) x :=
        modulation_coeff_as_translate hp ha hu₀ hu (T := T.toContinuousLinearMap) hT hB k
          x ((T ^ k) x) (hpow x k)
      simp_rw [he]
      exact P.smul_mem _ (Submodule.subset_span (Set.mem_range_self k))
    simpa only [F, neg_zero, modulation_zero] using
      pointwise_closure_of_fourier P F (continuous_conjugated_orbit hp B) hc 0
  · intro h
    ext1 x
    have hclosed : IsClosed {C : Lp p → Lp p | C (T x) = T (C x)} :=
      isClosed_eq (continuous_apply _) (T.continuous.comp (continuous_apply _))
    refine closure_minimal ?_ hclosed h
    intro C hC
    change C (T x) = T (C x)
    induction hC using Submodule.span_induction with
    | mem C h =>
      obtain ⟨k,rfl⟩ := h
      exact congrArg (fun S : Lp p ≃L[ℂ] Lp p ↦ S x) ((Commute.refl T).zpow_left k).eq
    | zero => exact (map_zero T).symm
    | add C D _ _ hc hd => simp only [Pi.add_apply, map_add, hc, hd]
    | smul c C _ hc => simp only [Pi.smul_apply, map_smul, hc]

end TI
