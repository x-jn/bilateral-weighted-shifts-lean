module

public import HardyExtension
public import HardyIndex

@[expose] public section

/-!
# Division in the intersection with the Hardy space

Only a nonzero intersection with the one-sided space is needed from Esterle and Volberg.
For every bilateral weight in the class `S`, a geometric series of backward translations
divides by a linear factor. At a zero of the function the resulting vector is supported
on nonnegative indices. The argument applies to any closed translation-invariant subspace.
-/

open scoped ENNReal
open Filter Topology
noncomputable section

namespace TI.Hardy

variable {ω : ℤ → ℝ} {T : ℤ → Lp 2 →L[ℂ] Lp 2} {M : Submodule ℂ (Lp 2)}

private def distortion (ω : ℤ → ℝ) (k : ℤ) : ℝ := ⨆ p : ℤ, ω (k + p) / ω p

private lemma distortion_nonneg (hw : S ω) (k : ℤ) : 0 ≤ distortion ω k :=
  (div_nonneg (hw.pos _).le (hw.pos _).le).trans (le_ciSup (hw.ratios_bounded k) 0)

private lemma translate_bound (hw : S ω) (hT : Translates ω T) (k : ℤ) (x : Lp 2) :
    ‖T k x‖ ≤ distortion ω k * ‖x‖ := by
  let y : Lp 2 := ⟨fun n => x (n - k), memℓp_comp_equiv (Equiv.subRight k) x.memℓp⟩
  have hy : ‖y‖ = ‖x‖ := norm_comp_equiv (Equiv.subRight k) x y fun _ => rfl
  have h : ‖T k x‖ ≤ ‖distortion ω k • lp.toNorm y‖ := by
    refine lp.norm_mono (by norm_num) fun n => le_trans ?_ (Real.le_norm_self _)
    change ‖T k x n‖ ≤ distortion ω k * ‖x (n - k)‖
    have hω : (ω n : ℂ) ≠ 0 := by exact_mod_cast (hw.pos n).ne'
    have he : T k x n = (ω n : ℂ) / (ω (n - k) : ℂ) * x (n - k) := by
      rw [(div_eq_iff hω).mp (hT k x n)]
      ring
    rw [he, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hw.pos n).le, Real.norm_of_nonneg (hw.pos (n - k)).le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [show k + (n - k) = n by omega, distortion] using!
      le_ciSup (hw.ratios_bounded k) (n - k)
  rwa [norm_smul, lp.norm_toNorm, hy, Real.norm_of_nonneg (distortion_nonneg hw k)] at h

private lemma summable_backward (hw : S ω) (hT : Translates ω T) (x : Lp 2)
    (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => z ^ n • T (-(n : ℤ)) x) := by
  have hinj : Function.Injective (fun n : ℕ => -(n : ℤ)) := by intro m n h; simpa using h
  have ht : Tendsto (fun n : ℕ => -(n : ℤ)) atTop cofinite := by
    simpa only [Nat.cofinite_eq_atTop] using hinj.tendsto_cofinite
  have hlim : Tendsto (fun n : ℕ => distortion ω (-(n : ℤ)) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Int.natAbs_neg, Int.natAbs_natCast, distortion] using!
      hw.root.comp ht
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hz
  have hr := (norm_nonneg z).trans hr₁.le
  have hb := (hlim.const_mul ‖z‖).eventually_lt_const (by rwa [mul_one] : ‖z‖ * 1 < r)
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hr hr₂).mul_right ‖x‖) ?_
  filter_upwards [hb, eventually_ne_atTop (0 : ℕ)] with n hn hn₀
  rw [norm_smul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (translate_bound hw hT _ x) (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h₀ := distortion_nonneg hw (-(n : ℤ))
  have h : (‖z‖ * distortion ω (-(n : ℤ)) ^ (n : ℝ)⁻¹) ^ n ≤ r ^ n :=
    pow_le_pow_left₀ (by positivity) hn.le n
  rwa [mul_pow, Real.rpow_inv_natCast_pow h₀ hn₀] at h

private lemma shift_zero (hw : S ω) (hT : Translates ω T) (x : Lp 2) : T 0 x = x := by
  apply lp.ext
  funext n
  apply (div_left_inj₀ (by exact_mod_cast (hw.pos n).ne' : (ω n : ℂ) ≠ 0)).mp
  rw [hT, sub_zero]

private lemma shift_add (hw : S ω) (hT : Translates ω T) (a b : ℤ) (x : Lp 2) :
    T a (T b x) = T (a + b) x := by
  apply lp.ext
  funext n
  apply (div_left_inj₀ (by exact_mod_cast (hw.pos n).ne' : (ω n : ℂ) ≠ 0)).mp
  rw [hT, hT, hT, sub_sub]

private def term (T : ℤ → Lp 2 →L[ℂ] Lp 2) (x : Lp 2) (z : ℂ) (n : ℕ) : Lp 2 :=
  z ^ n • T (-(n : ℤ) - 1) x

private lemma summable_term (hw : S ω) (hT : Translates ω T) (x : Lp 2)
    (z : ℂ) (hz : ‖z‖ < 1) : Summable (term T x z) := by
  refine (summable_backward hw hT (T (-1) x) z hz).congr fun n => ?_
  rw [term, shift_add hw hT, sub_eq_add_neg]

private lemma shift_sum (hw : S ω) (hT : Translates ω T) {x y : Lp 2} {z : ℂ}
    (hy : HasSum (term T x z) y) : T 1 y = x + z • y := by
  have hsum := (T 1).hasSum hy
  have h₀ : T 1 (term T x z 0) = x := by
    simp only [term, pow_zero, one_smul, shift_add hw hT]
    norm_num
    exact shift_zero hw hT x
  have htail : HasSum (fun n : ℕ => T 1 (term T x z (n + 1))) (z • y) := by
    refine (hy.const_smul z).congr_fun fun n => ?_
    rw [term, map_smul, shift_add hw hT, show (1 : ℤ) + (-↑(n+1) - 1) = -↑n - 1 by omega,
      term, smul_smul, pow_succ']
  rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add, h₀, htail.tsum_eq]

private lemma coeff_neg_one (hT : Translates ω T) {x : H} {y : Lp 2} {z : ℂ}
    (hy : HasSum (term T x.val z) y) : y (-1) / (ω (-1) : ℂ) = eval (plus ω) x z := by
  have he : HasSum (fun n : ℕ => term T x.val z n (-1) / (ω (-1) : ℂ))
      (y (-1) / (ω (-1) : ℂ)) :=
    ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 (-1)).hasSum hy).div_const _
  symm
  unfold eval
  refine (he.congr_fun fun n => ?_).tsum_eq
  change x.val n / (ω n : ℂ) * z ^ n =
    z ^ n * T (-(n : ℤ) - 1) x.val (-1) / (ω (-1) : ℂ)
  rw [mul_div_assoc, hT, show (-1 : ℤ) - (-↑n - 1) = n by omega, mul_comm]

private lemma nonnegative_support (hw : S ω) (hT : Translates ω T) {x : H}
    {y : Lp 2} {z : ℂ} (hy : HasSum (term T x.val z) y) (hz : eval (plus ω) x z = 0) :
    y ∈ positive := by
  have hω : ∀ n, (ω n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hw.pos n).ne'
  have hneg : ∀ k : ℕ, y (-(k : ℤ) - 1) = 0 := by
    intro k
    induction k with
    | zero =>
      have h := (coeff_neg_one hT hy).trans hz
      simpa using (div_eq_zero_iff.mp h).resolve_right (hω _)
    | succ k ih =>
      have h := hT 1 y (-(k : ℤ) - 1)
      rw [shift_sum hw hT hy] at h
      change (x.val (-↑k - 1) + z * y (-↑k - 1)) / (ω (-↑k - 1) : ℂ) = _ at h
      rw [(mem_positive _).mp x.property _ (by omega), ih, mul_zero, add_zero, zero_div] at h
      rw [show (-(k.succ : ℤ) - 1) = -↑k - 1 - 1 by omega]
      exact (div_eq_zero_iff.mp h.symm).resolve_right (hω _)
  rw [mem_positive]
  intro n hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
  rw [show n = -(k : ℤ) - 1 by omega]
  exact hneg k

private lemma z_restriction (hw : S ω) (hT : Translates ω T) {Z : H →L[ℂ] H}
    (hZ : IsZ (plus ω) Z) (x : H) : (Z x).val = T 1 x.val := by
  apply lp.ext
  funext n
  apply (div_left_inj₀ (by exact_mod_cast (hw.pos n).ne' : (ω n : ℂ) ≠ 0)).mp
  rw [hT]
  rcases lt_or_ge n 0 with hn | hn
  · rw [(mem_positive _).mp (Z x).property _ hn, (mem_positive _).mp x.property _ (by omega),
      zero_div, zero_div]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  cases n with
  | zero =>
    rw [(mem_positive _).mp x.property _ (by norm_num), zero_div]
    exact (hZ x).1
  | succ n =>
    rw [show (n.succ : ℤ) - 1 = n by omega]
    exact (hZ x).2 n

private lemma shift_mem (hMi : ∀ k, T k '' (M : Set (Lp 2)) = M) {x : Lp 2} (hx : x ∈ M)
    (k : ℤ) : T k x ∈ M := by
  change T k x ∈ (M : Set (Lp 2))
  rw [← hMi k]
  exact ⟨x, hx, rfl⟩

/-- For every weight in `S`, the intersection of a closed bilateral invariant space
with the one-sided space has the division property on the open unit disc. -/
theorem division_of_translations (hw : S ω) (hT : Translates ω T)
    {Z : H →L[ℂ] H} (hZ : IsZ (plus ω) Z) (hMc : IsClosed (M : Set (Lp 2)))
    (hMi : ∀ k, T k '' (M : Set (Lp 2)) = M) :
    Division (plus ω) Z (M.comap positive.subtype) := by
  intro z hz x hx hzero
  let y := ∑' n, term T x.val z n
  have hy : HasSum (term T x.val z) y := (summable_term hw hT x.val z hz).hasSum
  have hym : y ∈ M := by
    refine hMc.mem_of_tendsto hy (Eventually.of_forall fun s => ?_)
    exact M.sum_mem fun n _ => M.smul_mem _ (shift_mem hMi (show x.val ∈ M from hx) _)
  let u : H := ⟨y, nonnegative_support hw hT hy hzero⟩
  refine ⟨u, hym, Subtype.ext ?_⟩
  change (Z u).val - z • y = x.val
  rw [z_restriction hw hT hZ]
  exact sub_eq_of_eq_add (shift_sum hw hT hy)

private lemma proper_intersection (hw : S ω) (hT : Translates ω T)
    (hMc : IsClosed (M : Set (Lp 2))) (hM₁ : M ≠ ⊤)
    (hMi : ∀ k, T k '' (M : Set (Lp 2)) = M) : M.comap positive.subtype ≠ ⊤ := by
  intro hfull
  have hsingle : ∀ (j : ℤ) (c : ℂ), (lp.single 2 j c : Lp 2) ∈ M := by
    intro j c
    let x : Lp 2 := lp.single 2 j c
    have hy : T (-j) x ∈ positive := by
      rw [mem_positive]
      intro n hn
      apply (div_left_inj₀ (by exact_mod_cast (hw.pos n).ne' : (ω n : ℂ) ≠ 0)).mp
      rw [hT, lp.single_apply_ne _ _ _ (by omega : n - -j ≠ j), zero_div, zero_div]
    have hym : T (-j) x ∈ M := by
      change (⟨_, hy⟩ : H) ∈ M.comap positive.subtype
      rw [hfull]
      exact Submodule.mem_top
    have h := shift_mem hMi hym j
    rw [shift_add hw hT, add_neg_cancel, shift_zero hw hT] at h
    exact h
  apply hM₁
  rw [eq_top_iff]
  intro x _
  refine hMc.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
    (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun j _ => hsingle j (x j)

/-- The external intersection statement used below. It asks only for a nonzero
one-sided vector in each nontrivial invariant subspace under the hypotheses of
Esterle and Volberg, Theorem 5.8. -/
def EVIntersection : Prop :=
  ∀ ω : ℤ → ℝ, S ω → Conditions58 ω →
    ∀ T : ℤ → Lp 2 →L[ℂ] Lp 2, Translates ω T →
    ∀ M : Submodule ℂ (Lp 2), IsClosed (M : Set (Lp 2)) → M ≠ ⊥ → M ≠ ⊤ →
      T 1 '' (M : Set (Lp 2)) = M → ∃ x : H, x ≠ 0 ∧ x.val ∈ M

/-- The representation in Theorem 5.8 implies the required intersection. -/
theorem intersection_of_EV58 (representation : EV58) : EVIntersection := by
  intro ω hw h58 T hT M hMc hM₀ hM₁ hMi
  obtain ⟨Z, hZ⟩ := exists_z hw.pos hT
  obtain ⟨N, _, hfree, _, hgen⟩ := representation ω hw h58 T hT Z hZ M hMc hM₀ hM₁ hMi
  obtain ⟨x, hx, v, hv, hval⟩ := hfree 0 (by simp)
  refine ⟨x, ?_, ?_⟩
  · intro he
    subst x
    apply hv
    exact hval.unique (by simp [coeff])
  · rw [hgen, generated]
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    exact ⟨0, le_rfl, x, hx, shift_zero hw hT _⟩

/-- Corollary 6 from the external intersection statement alone. The coefficient
space, extension, bilateral invariant subspace, division, absence of common zeros
and dimension of the quotient are all constructed or proved here. -/
theorem corollary_of_intersection (intersection : EVIntersection) (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧
      ∃ N : Submodule ℂ H, IsClosed (N : Set H) ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ZeroFree σ N ∧
        ∃ hi : ∀ x ∈ N, Z x ∈ N, Module.rank ℂ (N ⧸ zRange Z N hi) = 1 := by
  obtain ⟨ω, hw, h58, rfl⟩ := ev62 σ hσ
  obtain ⟨C, h1, h2⟩ := hw.adjacent
  obtain ⟨T, hT, _, _, M, hMc, hM₀, hM₁, hMi⟩ := lp_translation_action 2 ω hw.pos C h1 h2
  obtain ⟨Z, hZ⟩ := exists_z hw.pos hT
  let N := M.comap positive.subtype
  have hNc : IsClosed (N : Set H) := hMc.preimage positive.subtypeL.continuous
  have hN₀ : N ≠ ⊥ := by
    obtain ⟨x, hx, hxm⟩ := intersection ω hw h58 T hT M hMc hM₀ hM₁ (hMi 1)
    intro he
    have hx' : x ∈ N := hxm
    rw [he, Submodule.mem_bot] at hx'
    exact hx hx'
  have hi : ∀ x ∈ N, Z x ∈ N := by
    intro x hx
    change (Z x).val ∈ M
    rw [z_restriction hw hT hZ]
    exact shift_mem hMi hx _
  have hd := division_of_translations hw hT hZ hMc hMi
  obtain ⟨hfree, hindex⟩ := zeroFree_index_of_division hσ hZ hN₀ hi hd
  exact ⟨Z, hZ, N, hNc, hN₀, proper_intersection hw hT hMc hM₁ hMi, hfree, hi, hindex⟩

end TI.Hardy

#print axioms TI.Hardy.division_of_translations
#print axioms TI.Hardy.intersection_of_EV58
#print axioms TI.Hardy.corollary_of_intersection
