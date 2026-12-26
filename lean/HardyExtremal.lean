module

public import HardyDivision

@[expose] public section

/-!
# An extremal vector in a Hardy subspace with division

The constant coefficient identifies the affine slice on which we minimize the norm.
The minimizer is orthogonal to every shifted vector in the subspace. At a zero in
the open disc, division would force strict contraction of a nonzero vector. For an
expansive shift we therefore obtain a single zero-free noncyclic function.

A bound on all backward ratios gives the same conclusion by an equivalent
nondecreasing weight. The application to a given weight keeps the bilateral
intersection theorem explicit.

The final section proves the precise criterion for the polynomial `1 - z` directly.
-/

open scoped ENNReal InnerProductSpace
open Filter Topology
noncomputable section
namespace TI.Hardy

variable {σ : ℕ → ℝ} {Z : H →L[ℂ] H} {N : Submodule ℂ H}

/-- In a proper closed invariant subspace every vector is noncyclic. -/
theorem noncyclic_of_mem (hc : IsClosed (N : Set H)) (hp : N ≠ ⊤)
    (hi : ∀ y ∈ N, Z y ∈ N) {x : H} (hx : x ∈ N) :
    (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) x)).topologicalClosure ≠ ⊤ := by
  have hpow (n : ℕ) : (Z ^ n) x ∈ N := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ']
      exact hi _ ih
  have hle : (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) x)).topologicalClosure ≤ N := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hc
    rintro _ ⟨n, rfl⟩
    exact hpow n
  intro h
  exact hp (top_unique (h ▸ hle))

/-- Minimize in the norm supplied by an embedding. A lower bound on the
embedding makes the image of the constant-term kernel closed. -/
private theorem exists_mapped_extremal (hσ : SPlus σ) (hZ : IsZ σ Z)
    (hc : IsClosed (N : Set H)) (hn : N ≠ ⊥) (hd : Division σ Z N)
    (U : H →L[ℂ] H) (hU : ∀ x, ‖x‖ ≤ ‖U x‖) :
    ∃ f ∈ N, coeff σ f 0 = 1 ∧ ∀ u ∈ N, coeff σ u 0 = 0 → ⟪U u, U f⟫_ℂ = 0 := by
  let : CompleteSpace H := @IsClosed.completeSpace_coe _ _ _ _ positive_closed
  let φ : H →L[ℂ] ℂ := (σ 0 : ℂ)⁻¹ •
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 0 ∘L positive.subtypeL)
  have hφ (x : H) : φ x = coeff σ x 0 := by
    change (σ 0 : ℂ)⁻¹ * x.val 0 = x.val 0 / (σ 0 : ℂ)
    rw [div_eq_inv_mul]
  let K := N ⊓ LinearMap.ker φ.toLinearMap
  have hk : IsClosed (K : Set H) := hc.inter φ.isClosed_ker
  let P := K.map U.toLinearMap
  have hanti : AntilipschitzWith 1 U := U.antilipschitz_of_bound (by simpa using hU)
  have hp : IsClosed (P : Set H) :=
    (hanti.isClosedEmbedding U.uniformContinuous).isClosedMap _ hk
  let : CompleteSpace P := @IsClosed.completeSpace_coe _ _ _ _ hp
  obtain ⟨x, hx, hx₀⟩ := exists_coeff_zero_ne hσ hZ hn hd
  obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.mp (P.starProjection_apply_mem (U x))
  change U y = P.starProjection (U x) at hy'
  have hmem : y ∈ N ∧ φ y = 0 := hy
  have ho : U (x - y) ∈ Pᗮ := by
    rw [map_sub, hy']
    exact Submodule.sub_starProjection_mem_orthogonal _
  refine ⟨(φ x)⁻¹ • (x - y), N.smul_mem _ (N.sub_mem hx hmem.1), ?_, ?_⟩
  · rw [← hφ, map_smul, map_sub, hmem.2, sub_zero, smul_eq_mul,
      inv_mul_cancel₀ (by rwa [hφ])]
  · intro u hu hu₀
    have huk : u ∈ K := ⟨hu, (hφ u).trans hu₀⟩
    have hup : U u ∈ P := Submodule.mem_map_of_mem huk
    rw [map_smul]
    exact (P.mem_orthogonal _).mp (P.orthogonal.smul_mem _ ho) _ hup

/-- Orthogonal projection constructs a normalized vector in the subspace perpendicular
to all vectors in it with zero constant coefficient. -/
theorem exists_extremal (hσ : SPlus σ) (hZ : IsZ σ Z)
    (hc : IsClosed (N : Set H)) (hn : N ≠ ⊥) (hd : Division σ Z N) :
    ∃ f ∈ N, coeff σ f 0 = 1 ∧ ∀ u ∈ N, coeff σ u 0 = 0 → ⟪u, f⟫_ℂ = 0 :=
  exists_mapped_extremal hσ hZ hc hn hd (ContinuousLinearMap.id ℂ H) (fun _ => le_rfl)

private theorem defect {u f y : H} {z : ℂ} (ho : ⟪u, f⟫_ℂ = 0) (he : u - z • y = f) :
    ‖u‖ ^ 2 + ‖f‖ ^ 2 = (‖z‖ * ‖y‖) ^ 2 := by
  have h := @norm_sub_sq ℂ _ _ _ _ u f
  have hsub : u - f = z • y := by rw [← he, sub_sub_cancel]
  rw [hsub, norm_smul, ho, map_zero, mul_zero, sub_zero] at h
  exact h.symm

/-- At a zero, the norm of the shifted quotient is at most the radius times
the norm of the quotient.
In fact the square norm of the extremal vector is the exact defect. -/
theorem extremal_defect (hZ : IsZ σ Z) (hi : ∀ y ∈ N, Z y ∈ N)
    {f : H} (ho : ∀ u ∈ N, coeff σ u 0 = 0 → ⟪u, f⟫_ℂ = 0)
    {y : H} (hy : y ∈ N) {z : ℂ} (he : Z y - z • y = f) :
    ‖Z y‖ ^ 2 + ‖f‖ ^ 2 = (‖z‖ * ‖y‖) ^ 2 :=
  defect (ho _ (hi y hy) (hZ y).1) he

/-- It suffices that the shift on the subspace be expansive in an equivalent
Hilbert norm. The embedding implements that norm without changing the coefficients. -/
theorem zeroFree_noncyclic_of_renorming (hσ : SPlus σ) (hZ : IsZ σ Z)
    (hc : IsClosed (N : Set H)) (hn : N ≠ ⊥) (hp : N ≠ ⊤)
    (hi : ∀ y ∈ N, Z y ∈ N) (hd : Division σ Z N)
    (U : H →L[ℂ] H) (hU : ∀ x, ‖x‖ ≤ ‖U x‖) (hexp : ∀ y ∈ N, ‖U y‖ ≤ ‖U (Z y)‖) :
    ∃ f ∈ N, coeff σ f 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => coeff σ f n * z ^ n) v) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤ := by
  obtain ⟨f, hf, hf₀, ho⟩ := exists_mapped_extremal hσ hZ hc hn hd U hU
  refine ⟨f, hf, hf₀, ?_, noncyclic_of_mem hc hp hi hf⟩
  intro z hz
  refine ⟨eval σ f z, ?_, (Summable.of_norm (coeff_summable hσ f z hz)).hasSum⟩
  intro hzero
  obtain ⟨y, hy, he⟩ := hd z hz f hf hzero
  have hne : f ≠ 0 := by
    intro h
    simp [h, coeff] at hf₀
  have hle : ‖z‖ * ‖U y‖ ≤ ‖U (Z y)‖ :=
    (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans (hexp y hy)
  have he' : U (Z y) - z • U y = U f := by rw [← map_smul, ← map_sub, he]
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  rw [← defect (ho _ (hi y hy) (hZ y).1) he'] at hsq
  have hpos : 0 < ‖U f‖ := (norm_pos_iff.mpr hne).trans_le (hU f)
  exact (not_le_of_gt (lt_add_of_pos_right _ (pow_pos hpos 2))) hsq

/-- Expansion on the invariant subspace suffices to obtain one normalized
zero-free function whose nonnegative polynomial orbit has proper closure. -/
theorem zeroFree_noncyclic_of_expansive (hσ : SPlus σ) (hZ : IsZ σ Z)
    (hc : IsClosed (N : Set H)) (hn : N ≠ ⊥) (hp : N ≠ ⊤)
    (hi : ∀ y ∈ N, Z y ∈ N) (hd : Division σ Z N) (hexp : ∀ y ∈ N, ‖y‖ ≤ ‖Z y‖) :
    ∃ f ∈ N, coeff σ f 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => coeff σ f n * z ^ n) v) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤ :=
  zeroFree_noncyclic_of_renorming hσ hZ hc hn hp hi hd
    (ContinuousLinearMap.id ℂ H) (fun _ => le_rfl) hexp

private theorem expansive_aux (hZ : IsZ σ Z) {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    (hm : Monotone τ) (U : H → H)
    (hu : ∀ x, HasSum (fun n => ‖coeff σ x n‖ ^ 2 * τ n ^ 2) (‖U x‖ ^ 2))
    (x : H) : ‖U x‖ ≤ ‖U (Z x)‖ := by
  have hx := hu x
  have hz := hu (Z x)
  have hs : ‖U x‖ ^ 2 ≤ ‖U (Z x)‖ ^ 2 := by
    rw [← hx.tsum_eq, ← hz.tsum_eq, hz.summable.tsum_eq_zero_add, (hZ x).1, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add]
    refine hx.summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff 1).mpr hz.summable)
    rw [(hZ x).2 n]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hτ n).le (hm (Nat.le_succ n)) _) (sq_nonneg _)
  exact le_of_sq_le_sq hs (norm_nonneg _)

/-- For a nondecreasing coefficient weight the shift is expansive in the given norm. -/
theorem expansive_of_monotone (hσ : SPlus σ) (hZ : IsZ σ Z)
    (hm : Monotone σ) (x : H) : ‖x‖ ≤ ‖Z x‖ :=
  expansive_aux hZ hσ.pos hm id (coeff_hasSum hσ.pos) x

private lemma coeff_injective {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    {x y : H} (h : ∀ n, coeff τ x n = coeff τ y n) : x = y := by
  apply Subtype.ext
  apply lp.ext
  funext k
  rcases lt_or_ge k 0 with hk | hk
  · exact ((mem_positive _).mp x.property k hk).trans ((mem_positive _).mp y.property k hk).symm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hn : (τ n : ℂ) ≠ 0 := by exact_mod_cast (hτ n).ne'
  exact (div_left_inj₀ hn).mp (h n)

/-- The running maximum gives an explicit equivalent nondecreasing norm whenever
all backward ratios, over all starting points and all lags, have a common bound. -/
theorem expansive_renorming (hσ : SPlus σ) (hZ : IsZ σ Z)
    (hb : ∃ C : ℝ, ∀ i j : ℕ, i ≤ j → σ i ≤ C * σ j) :
    ∃ U : H →L[ℂ] H, (∀ x, ‖x‖ ≤ ‖U x‖) ∧ ∀ x, ‖U x‖ ≤ ‖U (Z x)‖ := by
  obtain ⟨C, hC⟩ := hb
  have hc : 0 < C := pos_of_mul_pos_left ((hσ.pos 0).trans_le (hC 0 0 le_rfl)) (hσ.pos 0).le
  let τ (n : ℕ) := ⨆ i : Fin (n+1), σ i
  have hle (i n : ℕ) (hin : i ≤ n) : σ i ≤ τ n :=
    le_ciSup (f := fun k : Fin (n+1) => σ k) (Finite.bddAbove_range _) ⟨i, Nat.lt_succ_of_le hin⟩
  have hm : Monotone τ := by
    intro i j hij
    exact ciSup_le fun k : Fin (i+1) => hle k j ((Nat.le_of_lt_succ k.isLt).trans hij)
  have hτ (n : ℕ) : 0 < τ n := (hσ.pos n).trans_le (hle n n le_rfl)
  have hu (n : ℕ) : τ n ≤ C * σ n :=
    ciSup_le fun k : Fin (n+1) => hC k n (Nat.le_of_lt_succ k.isLt)
  have hterm (x : H) (n : ℕ) :
      ‖coeff σ x n‖ ^ 2 * τ n ^ 2 ≤ C ^ 2 * (‖coeff σ x n‖ ^ 2 * σ n ^ 2) := by
    rw [mul_left_comm, ← mul_pow C (σ n) 2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hτ n).le (hu n) 2) (sq_nonneg _)
  have hs (x : H) : Summable (fun n => ‖coeff σ x n‖ ^ 2 * τ n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (hterm x)
      ((coeff_hasSum hσ.pos x).summable.mul_left (C ^ 2))
  choose U hU using fun x : H => exists_coeff hτ (coeff σ x) (hs x)
  have hadd (ρ : ℕ → ℝ) (x y : H) (n : ℕ) :
      coeff ρ (x+y) n = coeff ρ x n + coeff ρ y n := add_div _ _ _
  have hsmul (ρ : ℕ → ℝ) (c : ℂ) (x : H) (n : ℕ) :
      coeff ρ (c • x) n = c * coeff ρ x n := mul_div_assoc _ _ _
  let V : H →ₗ[ℂ] H :=
    { toFun := U
      map_add' := fun x y => coeff_injective hτ fun n => by
        rw [hU, hadd, hadd, hU, hU]
      map_smul' := fun c x => coeff_injective hτ fun n => by
        change coeff τ (U (c • x)) n = coeff τ (c • U x) n
        rw [hU, hsmul, hsmul, hU] }
  have hsum (x : H) : HasSum (fun n => ‖coeff σ x n‖ ^ 2 * τ n ^ 2) (‖U x‖ ^ 2) := by
    refine (coeff_hasSum hτ (U x)).congr_fun (fun n => ?_)
    rw [hU]
  have hbound (x : H) : ‖V x‖ ≤ C * ‖x‖ := by
    have hmajor := (coeff_hasSum hσ.pos x).mul_left (C ^ 2)
    refine le_of_sq_le_sq ?_ (by positivity)
    change ‖U x‖ ^ 2 ≤ _
    rw [mul_pow, ← (hsum x).tsum_eq, ← hmajor.tsum_eq]
    exact (hs x).tsum_le_tsum (hterm x) hmajor.summable
  refine ⟨V.mkContinuous C hbound, ?_, expansive_aux hZ hτ hm U hsum⟩
  intro x
  change ‖x‖ ≤ ‖U x‖
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← (coeff_hasSum hσ.pos x).tsum_eq, ← (hsum x).tsum_eq]
  exact (coeff_hasSum hσ.pos x).summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hσ.pos n).le (hle n n le_rfl) 2) (sq_nonneg _)) (hs x)

/-- Keep division in the conclusion of the one-sided intersection argument.
The only external input here is the indicated nonzero intersection property. -/
theorem exists_division_of_intersection (intersection : EVIntersection)
    (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧ ∃ N : Submodule ℂ H,
      IsClosed (N : Set H) ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ (∀ x ∈ N, Z x ∈ N) ∧ Division σ Z N := by
  obtain ⟨ω, hw, h58, rfl⟩ := ev62 σ hσ
  obtain ⟨C, h₁, h₂⟩ := hw.adjacent
  obtain ⟨T, hT, h₀, hadd, M, hMc, hMn, hMp, hMi⟩ := lp_translation_action 2 ω hw.pos C h₁ h₂
  have hω (n : ℤ) : (ω n : ℂ) ≠ 0 := by exact_mod_cast (hw.pos n).ne'
  have hpos : ∀ x ∈ positive, T 1 x ∈ positive := by
    intro x hx
    rw [mem_positive] at hx ⊢
    intro n hn
    apply (div_left_inj₀ (hω n)).mp
    rw [hT, hx _ (by omega), zero_div, zero_div]
  let Z : H →L[ℂ] H := (T 1).restrict hpos
  have hZ : IsZ (plus ω) Z := by
    intro x
    constructor
    · change T 1 x.val 0 / (ω 0 : ℂ) = 0
      rw [hT, (mem_positive _).mp x.property _ (by norm_num), zero_div]
    · intro n
      change T 1 x.val ((n+1 : ℕ) : ℤ) / (ω ((n+1 : ℕ) : ℤ) : ℂ) = x.val n / (ω n : ℂ)
      rw [hT, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  let N := M.comap positive.subtype
  have hm (j : ℤ) {x : Lp 2} (hx : x ∈ M) : T j x ∈ M := by
    change T j x ∈ (M : Set (Lp 2))
    rw [← hMi j]
    exact ⟨x, hx, rfl⟩
  refine ⟨Z, hZ, N, hMc.preimage positive.subtypeL.continuous, ?_, ?_,
    fun x hx => hm 1 (x := x.val) hx, division_of_translations hw hT hZ hMc hMi⟩
  · obtain ⟨x, hx, hxM⟩ := intersection ω hw h58 T hT M hMc hMn hMp (hMi 1)
    intro he
    have hxN : x ∈ N := hxM
    rw [he, Submodule.mem_bot] at hxN
    exact hx hxN
  · intro he
    have hsingle (j : ℤ) (c : ℂ) : (lp.single 2 j c : Lp 2) ∈ M := by
      let x : Lp 2 := lp.single 2 j c
      have hy : T (-j) x ∈ positive := by
        rw [mem_positive]
        intro n hn
        apply (div_left_inj₀ (hω n)).mp
        rw [hT, lp.single_apply_ne _ _ _ (by omega : n - -j ≠ j), zero_div, zero_div]
      have hyn : (⟨_, hy⟩ : H) ∈ N := by rw [he]; exact Submodule.mem_top
      have h : (T j ∘L T (-j)) x ∈ M := hm j (x := T (-j) x) hyn
      rw [hadd, add_neg_cancel, h₀] at h
      exact h
    apply hMp
    rw [eq_top_iff]
    intro x _
    refine hMc.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
      (Eventually.of_forall fun s => ?_)
    exact M.sum_mem fun j _ => hsingle j (x j)

/-- The single-function conclusion for nondecreasing weights, conditional only on
the external intersection property. -/
theorem zeroFree_noncyclic_of_monotone (intersection : EVIntersection)
    (σ : ℕ → ℝ) (hσ : SPlus σ) (hm : Monotone σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧ ∃ f : H, coeff σ f 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => coeff σ f n * z ^ n) v) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤ := by
  obtain ⟨Z, hZ, N, hc, hn, hp, hi, hd⟩ := exists_division_of_intersection intersection σ hσ
  obtain ⟨f, _, hf⟩ := zeroFree_noncyclic_of_expansive hσ hZ hc hn hp hi hd
    (fun x _ => expansive_of_monotone hσ hZ hm x)
  exact ⟨Z, hZ, f, hf⟩

/-- Single zero-free noncyclic vector when the weight is equivalent to a
nondecreasing one. The dependence on the intersection theorem is explicit. -/
theorem zeroFree_noncyclic_of_bounded_backward (intersection : EVIntersection)
    (σ : ℕ → ℝ) (hσ : SPlus σ) (hb : ∃ C : ℝ, ∀ i j : ℕ, i ≤ j → σ i ≤ C * σ j) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧ ∃ f : H, coeff σ f 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => coeff σ f n * z ^ n) v) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤ := by
  obtain ⟨Z, hZ, N, hc, hn, hp, hi, hd⟩ := exists_division_of_intersection intersection σ hσ
  obtain ⟨U, hU, hexp⟩ := expansive_renorming hσ hZ hb
  obtain ⟨f, _, hf⟩ := zeroFree_noncyclic_of_renorming hσ hZ hc hn hp hi hd U hU (fun x _ => hexp x)
  exact ⟨Z, hZ, f, hf⟩

/-! ## A boundary evaluation without the intersection theorem -/

lemma monomial_inner (hσ : SPlus σ) (hZ : IsZ σ Z)
    {e : H} (he : ∀ n : ℕ, coeff σ e n = if n = 0 then 1 else 0) (n : ℕ) (w : H) :
    ⟪(Z ^ n) e, w⟫_ℂ = w.val n * (σ n : ℂ) := by
  have hcoef : ∀ n m : ℕ, coeff σ ((Z ^ n) e) m = if m = n then 1 else 0 := by
    intro k
    induction k with
    | zero => simpa using he
    | succ k ih =>
      intro m
      rw [pow_succ']
      change coeff σ (Z ((Z ^ k) e)) m = _
      cases m with
      | zero => simpa using (hZ ((Z ^ k) e)).1
      | succ m => rw [(hZ _).2, ih]; simp
  have hvec : ((Z ^ n) e).val = lp.single 2 (n : ℤ) (σ n : ℂ) := by
    apply lp.ext
    funext k
    rcases lt_or_ge k 0 with hk | hk
    · rw [(mem_positive _).mp ((Z ^ n) e).property k hk, lp.single_apply_ne _ _ _ (by omega)]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hσm : (σ m : ℂ) ≠ 0 := by exact_mod_cast (hσ.pos m).ne'
    rw [(div_eq_iff hσm).mp (hcoef n m)]
    by_cases hmn : m = n
    · subst m
      rw [ite_eq_left rfl, one_mul, lp.single_apply_self]
    · rw [ite_eq_right hmn, zero_mul, lp.single_apply_ne _ _ _ (by omega)]
  change ⟪((Z ^ n) e).val, w.val⟫_ℂ = _
  rw [hvec, lp.inner_single_left, RCLike.inner_apply, Complex.conj_ofReal]

/-- The polynomial `1 - z` is noncyclic exactly when evaluation at 1 is bounded,
equivalently when the reciprocals of the weights are square summable. -/
theorem one_sub_z_noncyclic_iff (hσ : SPlus σ) (hZ : IsZ σ Z)
    {e : H} (he : ∀ n : ℕ, coeff σ e n = if n = 0 then 1 else 0) :
    (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) (e - Z e))).topologicalClosure ≠ ⊤ ↔
      Summable (fun n : ℕ => (σ n)⁻¹ ^ 2) := by
  let : CompleteSpace H := @IsClosed.completeSpace_coe _ _ _ _ positive_closed
  let N := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) (e - Z e))).topologicalClosure
  have hc : IsClosed (N : Set H) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace N := @IsClosed.completeSpace_coe _ _ _ _ hc
  have hσ' (n : ℕ) : (σ n : ℂ) ≠ 0 := by exact_mod_cast (hσ.pos n).ne'
  have hdiff (n : ℕ) (w : H) : ⟪(Z ^ n) (e - Z e), w⟫_ℂ =
      w.val n * (σ n : ℂ) - w.val (n + 1 : ℕ) * (σ (n+1) : ℂ) := by
    have hpow : (Z ^ n) (Z e) = (Z ^ (n+1)) e := by rw [pow_succ]; rfl
    rw [map_sub, hpow, inner_sub_left, monomial_inner hσ hZ he, monomial_inner hσ hZ he]
  constructor
  · intro hp
    have hne : Nᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hp
    obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let c : ℂ := w.val 0 * σ 0
    have hcst (n : ℕ) : w.val n * (σ n : ℂ) = c := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hmem : (Z ^ n) (e - Z e) ∈ N :=
          Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))
        have h := (N.mem_orthogonal w).mp hw _ hmem
        rw [hdiff, sub_eq_zero] at h
        exact h.symm.trans ih
    have hv (n : ℕ) : w.val n = c / (σ n : ℂ) := (eq_div_iff (hσ' n)).mpr (hcst n)
    have hcn : c ≠ 0 := by
      intro hz
      apply hw₀
      apply Subtype.ext
      apply lp.ext
      funext j
      change w.val j = 0
      rcases lt_or_ge j 0 with hj | hj
      · exact (mem_positive _).mp w.property _ hj
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [hv, hz, zero_div]
    apply (summable_mul_left_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hcn))).mp
    refine (coeff_hasSum (σ := fun _ => 1) (fun _ => one_pos) w).summable.congr fun n => ?_
    simp [coeff, hv, Complex.norm_real, Real.norm_of_nonneg (hσ.pos n).le,
      div_eq_mul_inv, mul_pow]
  · intro h
    have hs : Summable fun n : ℕ => ‖(σ n : ℂ)⁻¹‖ ^ 2 * (1 : ℝ) ^ 2 := by
      refine h.congr fun n => ?_
      simp [Complex.norm_real, Real.norm_of_nonneg (hσ.pos n).le]
    obtain ⟨w, hw⟩ := exists_coeff (σ := fun _ => 1) (fun _ => one_pos)
      (fun n => (σ n : ℂ)⁻¹) hs
    have hval (n : ℕ) : w.val n * (σ n : ℂ) = 1 := by
      have h' : w.val n = (σ n : ℂ)⁻¹ := by simpa [coeff] using hw n
      rw [h', inv_mul_cancel₀ (hσ' n)]
    have hk : N ≤ LinearMap.ker (innerSL ℂ w).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (innerSL ℂ w).isClosed_ker
      rintro _ ⟨n, rfl⟩
      change ⟪w, (Z ^ n) (e - Z e)⟫_ℂ = 0
      rw [inner_eq_zero_symm, hdiff, hval, hval, sub_self]
    intro hn
    have hem : (Z ^ 0) e ∈ N := by rw [show N = ⊤ from hn]; exact Submodule.mem_top
    have hem' : ⟪w, (Z ^ 0) e⟫_ℂ = 0 := hk hem
    rw [inner_eq_zero_symm, monomial_inner hσ hZ he, hval] at hem'
    exact one_ne_zero hem'

/-- Direct single-function criterion. The witness has Taylor series `1 - z`. -/
theorem zeroFree_noncyclic_of_inv_sq (σ : ℕ → ℝ) (hσ : SPlus σ)
    (hs : Summable (fun n : ℕ => (σ n)⁻¹ ^ 2)) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧ ∃ f : H, coeff σ f 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => coeff σ f n * z ^ n) v) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤ := by
  obtain ⟨ω, hw, _, rfl⟩ := ev62 σ hσ
  obtain ⟨C, h₁, h₂⟩ := hw.adjacent
  obtain ⟨T, hT, _⟩ := lp_translation_action 2 ω hw.pos C h₁ h₂
  obtain ⟨Z, hZ⟩ := exists_z hw.pos hT
  obtain ⟨e, he⟩ := exists_coeff hσ.pos (fun n => if n = 0 then 1 else 0)
    (summable_of_ne_finset_zero (s := {0}) (by
      intro n hn
      simp at hn
      simp [hn]))
  refine ⟨Z, hZ, e - Z e, ?_, ?_, (one_sub_z_noncyclic_iff hσ hZ he).mpr hs⟩
  · have h : coeff (plus ω) (e - Z e) 0 = coeff (plus ω) e 0 - coeff (plus ω) (Z e) 0 :=
      sub_div _ _ _
    rw [h, (hZ e).1, sub_zero, he, ite_eq_left rfl]
  · intro z hz
    have he₁ : eval (plus ω) e z = 1 := by
      unfold eval
      rw [tsum_eq_single 0]
      · simp [he]
      · intro n hn
        simp [he, hn]
    have he₂ := z_evaluation hσ hZ e z hz
    rw [he₁, mul_one] at he₂
    have h₁ := (Summable.of_norm (coeff_summable hσ e z hz)).hasSum
    have h₂ := (Summable.of_norm (coeff_summable hσ (Z e) z hz)).hasSum
    unfold eval at he₁ he₂
    rw [he₁] at h₁
    rw [he₂] at h₂
    refine ⟨1 - z, sub_ne_zero.mpr (fun h => ?_), (h₁.sub h₂).congr_fun (fun n => ?_)⟩
    · rw [← h, norm_one] at hz
      exact lt_irrefl _ hz
    · change (e.val n - (Z e).val n) / (ω n : ℂ) * z ^ n =
        e.val n / (ω n : ℂ) * z ^ n - (Z e).val n / (ω n : ℂ) * z ^ n
      rw [sub_div, sub_mul]

end TI.Hardy

#print axioms TI.Hardy.noncyclic_of_mem
#print axioms TI.Hardy.exists_extremal
#print axioms TI.Hardy.extremal_defect
#print axioms TI.Hardy.zeroFree_noncyclic_of_expansive
#print axioms TI.Hardy.expansive_of_monotone
#print axioms TI.Hardy.exists_division_of_intersection
#print axioms TI.Hardy.zeroFree_noncyclic_of_monotone
#print axioms TI.Hardy.zeroFree_noncyclic_of_renorming
#print axioms TI.Hardy.expansive_renorming
#print axioms TI.Hardy.zeroFree_noncyclic_of_bounded_backward
#print axioms TI.Hardy.one_sub_z_noncyclic_iff
#print axioms TI.Hardy.zeroFree_noncyclic_of_inv_sq
