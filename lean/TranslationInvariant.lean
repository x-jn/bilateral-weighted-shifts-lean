module

public import Mathlib

@[expose] public section

/-!
# Translation-invariant subspaces of weighted `ℓ^p(ℤ)`

The numbering refers to `paper/main.tex`.

Main results
* `TI.exists_pair_exact`                      Theorem 1, including absolute convergence
* `TI.exists_real_pair_exact`                 Remark 10, with the same bounds
* `TI.exists_pair_bounds`                     Multiplicative-weight variant of Theorem 1
* `TI.exists_pair`                            Theorem 1, qualitative form
* `TI.exists_translation_invariant_subspace`  Corollary 2 for `ℓ^p(ℤ, w)`
* `TI.weighted_shift_hyperinvariant`          every nonzero bilateral weighted shift on `ℓ^p(ℤ)`,
                                              `1 ≤ p < ∞`, has a nontrivial hyperinvariant subspace
* `TI.shields_question_23`                    the case `p = 2` (Shields' Question 23)
-/

/-! ### Part 1 -/
section
open scoped BigOperators ComplexConjugate
open Finset Filter Topology Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace TI

variable {N : ℕ} [NeZero N]

/-- the character `x ↦ exp (2 π i x / N)` on `ZMod N` -/
def e (x : ZMod N) : ℂ := ZMod.stdAddChar x

lemma e_add (x y : ZMod N) : e (x + y) = e x * e y := AddChar.map_add_eq_mul _ _ _

lemma e_zero : e (0 : ZMod N) = 1 := AddChar.map_zero_eq_one _

lemma norm_e (x : ZMod N) : ‖e x‖ = 1 := by
  simp [e, ZMod.stdAddChar_apply]

lemma e_inj : Function.Injective (e : ZMod N → ℂ) := ZMod.injective_stdAddChar

lemma e_pow (x : ZMod N) (i : ℕ) : e x ^ i = e (x * (i : ZMod N)) := by
  unfold e
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]

lemma conj_e (x : ZMod N) : conj (e x) = e (-x) := by
  unfold e
  rw [AddChar.map_neg_eq_conj]

lemma sum_mono (i j : ℕ) (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    ∑ x : ZMod N, e x ^ i * conj (e x ^ j) = 0 := by
  classical
  have h1 : ∀ x : ZMod N, e x ^ i * conj (e x ^ j) = ZMod.stdAddChar (x * ((i : ZMod N) - (j : ZMod N))) := by
    intro x
    rw [e_pow, e_pow, conj_e, ← e_add]
    unfold e
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun x _ => h1 x),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  have h2 : ((i : ZMod N) - (j : ZMod N)) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    have := (ZMod.natCast_eq_natCast_iff' i j N).1 h
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
    exact hij this
  simp [h2]

/-- `V_d ⟂ span {χ_d, …, χ_{N-1}}` -/
lemma orth (P Q : ℂ[X]) (d : ℕ) (hd : d ≤ N) (hP : P.degree < d)
    (hQ : Q.degree < ((N - d : ℕ) : WithBot ℕ)) :
    ∑ x : ZMod N, P.eval (e x) * conj (e x ^ d * Q.eval (e x)) = 0 := by
  by_cases hP0 : P = 0
  · simp [hP0]
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hP' := (natDegree_lt_iff_degree_lt hP0).2 hP
  have hQ' := (natDegree_lt_iff_degree_lt hQ0).2 hQ
  have h1 : ∀ x : ZMod N, P.eval (e x) * conj (e x ^ d * Q.eval (e x)) =
      ∑ i ∈ range d, ∑ j ∈ range (N - d),
        (P.coeff i * conj (Q.coeff j)) * (e x ^ i * conj (e x ^ (d + j))) := by
    intro x
    rw [eval_eq_sum_range' hP', eval_eq_sum_range' hQ', Finset.mul_sum, map_sum,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, pow_add]
    ring
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.mul_sum, sum_mono i (d + j), mul_zero]
  · have := Finset.mem_range.1 hi; omega
  · have := Finset.mem_range.1 hj; omega
  · have := Finset.mem_range.1 hi; omega

/-- polynomials of degree `< n` are `c`-small at `0` for the weight `W` -/
def Small (n : ℕ) (W : ZMod N → ℝ) (c : ℝ) : Prop :=
  ∀ P : ℂ[X], P.degree < n →
    ‖P.eval (e (0 : ZMod N))‖ ^ 2 * W 0 ^ 2 ≤ c * ∑ x : ZMod N, ‖P.eval (e x)‖ ^ 2 * W x ^ 2

lemma Small.mono {n m : ℕ} {W : ZMod N → ℝ} {c : ℝ} (h : m ≤ n) (hs : Small n W c) :
    Small m W c := fun P hP => hs P (lt_of_lt_of_le hP (by exact_mod_cast h))

lemma small_zero {W : ZMod N → ℝ} {c : ℝ} : Small 0 W c := by
  intro P hP
  have : P = 0 := by
    rw [← Polynomial.degree_eq_bot]
    simpa using hP
  simp [this]

lemma not_small_top {W : ZMod N → ℝ} {c : ℝ} (hW : 0 < W 0) (hc : c < 1) : ¬ Small N W c := by
  classical
  intro h
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let P : ℂ[X] := ∑ i ∈ range N, X ^ i
  have hdeg : P.degree < N := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe N)]
    intro i hi
    rw [Polynomial.degree_X_pow]
    exact_mod_cast Finset.mem_range.1 hi
  have hev : ∀ x : ZMod N, P.eval (e x) = if x = 0 then (N : ℂ) else 0 := by
    intro x
    have h0 : P.eval (e x) = ∑ i ∈ range N, e x ^ i := by simp [P, eval_finsetSum]
    rw [h0]
    split_ifs with hx
    · simp [hx, e_zero]
    · have h1 : e x ≠ 1 := by
        intro h2
        exact hx (e_inj (h2.trans e_zero.symm))
      rw [geom_sum_eq h1, e_pow]
      simp [e_zero]
  have := h P hdeg
  simp only [hev, ite_true] at this
  rw [Finset.sum_eq_single (0 : ZMod N)] at this
  · simp only [ite_true] at this
    have h3 : (0 : ℝ) < ‖(N : ℂ)‖ ^ 2 * W 0 ^ 2 := by
      have : ‖(N : ℂ)‖ = N := by simp
      rw [this]; positivity
    nlinarith
  · intro b _ hb; simp [hb]
  · simp

lemma iter_le {W : ZMod N → ℝ} {H : ℝ} (hH : 1 ≤ H)
    (h1 : ∀ x, W (x + 1) ≤ H * W x) (j : ℕ) (x : ZMod N) : W (x + (j : ZMod N)) ≤ H ^ j * W x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := h1 (x + j)
    calc W (x + (j + 1 : ℕ)) = W (x + j + 1) := by push_cast; ring_nf
      _ ≤ H * W (x + (j : ZMod N)) := this
      _ ≤ H * (H ^ j * W x) := by gcongr
      _ = H ^ (j + 1) * W x := by ring

lemma iter_ge {W : ZMod N → ℝ} {H : ℝ} (hH : 1 ≤ H)
    (h2 : ∀ x, W x ≤ H * W (x + 1)) (j : ℕ) (x : ZMod N) : W x ≤ H ^ j * W (x + (j : ZMod N)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := h2 (x + j)
    calc W x ≤ H ^ j * W (x + (j : ZMod N)) := ih
      _ ≤ H ^ j * (H * W (x + j + 1)) := by gcongr
      _ = H ^ (j + 1) * W (x + (j + 1 : ℕ)) := by push_cast; ring_nf

/-- **Lemma 7.** A small evaluation at zero controls every nonnegative integer translate
in any translation-invariant subspace of the functions on the finite cycle. -/
theorem small_shift (V : Submodule ℂ (ZMod N → ℂ))
    (hV : ∀ g ∈ V, ∀ m : ZMod N, (fun x => g (x + m)) ∈ V)
    (u : ZMod N → ℝ) (ℓ δ : ℝ) (hδ : 0 ≤ δ) (hu : ∀ x, |u (x + 1) - u x| ≤ ℓ)
    (hs : ∀ g ∈ V, ‖g 0‖ ^ 2 * Real.exp (2 * u 0) ≤
      δ * ∑ x, ‖g x‖ ^ 2 * Real.exp (2 * u x))
    (g : ZMod N → ℂ) (hg : g ∈ V) (j : ℕ) :
    ‖g j‖ ^ 2 * Real.exp (2 * u j) ≤
      Real.exp (4 * j * ℓ) * δ * ∑ x, ‖g x‖ ^ 2 * Real.exp (2 * u x) := by
  let W := fun x => Real.exp (2 * u x)
  let H := Real.exp (2 * ℓ)
  have hℓ : 0 ≤ ℓ := (abs_nonneg _).trans (hu 0)
  have hH : 1 ≤ H := Real.one_le_exp_iff.mpr (by positivity)
  have hH0 : 0 < H := Real.exp_pos _
  have h1 (x : ZMod N) : W (x + 1) ≤ H * W x := by
    simp only [W, H, ← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (hu x)).2]
  have h2 (x : ZMod N) : W x ≤ H * W (x + 1) := by
    simp only [W, H, ← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (hu x)).1]
  have h0 := hs _ (hV g hg j)
  simp only [zero_add] at h0
  have hj : W j ≤ H ^ j * W 0 := by simpa using iter_le hH h1 j 0
  have hsum : ∑ x : ZMod N, ‖g (x + j)‖ ^ 2 * W x ≤ H ^ j * ∑ x, ‖g x‖ ^ 2 * W x := by
    rw [← Equiv.sum_comp (Equiv.addRight (j : ZMod N)) (fun x => ‖g x‖ ^ 2 * W x),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [Equiv.coe_addRight]
    rw [mul_left_comm (H ^ j)]
    exact mul_le_mul_of_nonneg_left (iter_ge hH h2 j x) (sq_nonneg _)
  have hpow : Real.exp (4 * j * ℓ) = H ^ j * H ^ j := by
    dsimp only [H]
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hpow]
  calc
    ‖g j‖ ^ 2 * W j ≤ ‖g j‖ ^ 2 * (H ^ j * W 0) := by gcongr
    _ = H ^ j * (‖g j‖ ^ 2 * W 0) := by ring
    _ ≤ H ^ j * (δ * (H ^ j * ∑ x, ‖g x‖ ^ 2 * W x)) :=
      mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left hsum hδ)) (by positivity)
    _ = H ^ j * H ^ j * δ * ∑ x, ‖g x‖ ^ 2 * W x := by ring

/-- the shifted polynomial -/
lemma eval_shift (P : ℂ[X]) (j x : ZMod N) :
    (P.comp (C (e j) * X)).eval (e x) = P.eval (e (x + j)) := by
  rw [eval_comp]
  simp only [eval_mul, eval_C, eval_X]
  rw [e_add, mul_comm]

lemma degree_shift (P : ℂ[X]) (b : ℂ) (n : ℕ) (hP : P.degree < n) :
    (P.comp (C b * X)).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero] at hP ⊢
  intro m hm
  rw [comp_C_mul_X_coeff, hP m hm, zero_mul]

lemma Small.shift {n : ℕ} {W : ZMod N → ℝ} {c H : ℝ} (hs : Small n W c) (hc : 0 ≤ c)
    (hW : ∀ x, 0 ≤ W x) (hH : 1 ≤ H) (h1 : ∀ x, W (x + 1) ≤ H * W x)
    (h2 : ∀ x, W x ≤ H * W (x + 1)) (P : ℂ[X]) (hP : P.degree < n) (j : ℕ) :
    ‖P.eval (e (j : ZMod N))‖ ^ 2 * W (j : ZMod N) ^ 2 ≤
      H ^ (4 * j) * c * ∑ x : ZMod N, ‖P.eval (e x)‖ ^ 2 * W x ^ 2 := by
  have h0 := hs (P.comp (C (e (j : ZMod N)) * X)) (degree_shift P _ n hP)
  simp only [eval_shift, zero_add] at h0
  have hH0 : 0 ≤ H := by linarith
  have h3 : ∑ x : ZMod N, ‖P.eval (e (x + (j : ZMod N)))‖ ^ 2 * W x ^ 2 ≤
      H ^ (2 * j) * ∑ x : ZMod N, ‖P.eval (e x)‖ ^ 2 * W x ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.addRight (j : ZMod N)) (fun x => ‖P.eval (e x)‖ ^ 2 * W x ^ 2),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [Equiv.coe_addRight]
    have h4 := iter_ge hH h2 j x
    have h5 : W x ^ 2 ≤ (H ^ j * W (x + (j : ZMod N))) ^ 2 := pow_le_pow_left₀ (hW x) h4 2
    calc ‖P.eval (e (x + (j : ZMod N)))‖ ^ 2 * W x ^ 2
        ≤ ‖P.eval (e (x + (j : ZMod N)))‖ ^ 2 * (H ^ j * W (x + (j : ZMod N))) ^ 2 := by gcongr
      _ = _ := by ring
  have h6 : W (j : ZMod N) ^ 2 ≤ (H ^ j * W 0) ^ 2 := by
    refine pow_le_pow_left₀ (hW _) ?_ 2
    simpa using iter_le hH h1 j 0
  calc ‖P.eval (e (j : ZMod N))‖ ^ 2 * W j ^ 2
      ≤ ‖P.eval (e (j : ZMod N))‖ ^ 2 * (H ^ j * W 0) ^ 2 := by gcongr
    _ = H ^ (2 * j) * (‖P.eval (e (j : ZMod N))‖ ^ 2 * W 0 ^ 2) := by ring
    _ ≤ H ^ (2 * j) * (c * (H ^ (2 * j) * ∑ x : ZMod N, ‖P.eval (e x)‖ ^ 2 * W x ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left h3 hc)) (by positivity)
    _ = _ := by ring

end TI

end
end

/-! ### Part 2 -/
section
open scoped BigOperators ComplexConjugate
open Finset Filter Topology Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace TI

variable {N : ℕ} [NeZero N]

lemma card_initial_segment (k : ℕ) (hN : k ≤ N) : (univ.filter (fun x : ZMod N => x.val < k)).card = k := by
  classical
  have h1 : (univ.filter (fun x : ZMod N => x.val < k)) =
      (range k).image (fun i : ℕ => (i : ZMod N)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro h; exact ⟨x.val, h, ZMod.natCast_zmod_val x⟩
    · rintro ⟨i, hi, rfl⟩
      rw [ZMod.val_natCast_of_lt (by omega)]; exact hi
  rw [h1, card_image_of_injOn, card_range]
  intro i hi j hj hij
  have hi' : i < k := by simpa using hi
  have hj' : j < k := by simpa using hj
  have h2 := (ZMod.natCast_eq_natCast_iff' i j N).1 hij
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2

lemma card_lt5 (hN : 5 ≤ N) : (univ.filter (fun x : ZMod N => x.val < 5)).card = 5 :=
  card_initial_segment 5 hN

lemma finrank_degreeLT (d : ℕ) : Module.finrank ℂ (degreeLT ℂ d) = d := by
  rw [(degreeLTEquiv ℂ d).finrank_eq]; simp

instance (d : ℕ) : FiniteDimensional ℂ (degreeLT ℂ d) :=
  Module.Finite.equiv (degreeLTEquiv ℂ d).symm

/-- dimension count -/
lemma exists_pq (d n2 : ℕ) (u v : ZMod N → ℂ) (S : Finset (ZMod N)) (hcard : N < d + n2 + S.card) :
    ∃ p q : ℂ[X], p.degree < d ∧ q.degree < n2 ∧ (p ≠ 0 ∨ q ≠ 0) ∧
      ∀ x, x ∉ S → u x * p.eval (e x) + v x * q.eval (e x) = 0 := by
  classical
  let Φ : (degreeLT ℂ d × degreeLT ℂ n2) →ₗ[ℂ] ({x : ZMod N // x ∉ S} → ℂ) :=
    { toFun := fun pq x => u x * (pq.1 : ℂ[X]).eval (e (x : ZMod N)) +
        v x * (pq.2 : ℂ[X]).eval (e (x : ZMod N))
      map_add' := by
        intro a b; ext x; simp; ring
      map_smul' := by
        intro c a; ext x; simp; ring }
  have hc : Fintype.card {x : ZMod N // x ∉ S} = N - S.card := by
    rw [Fintype.card_subtype]
    have : (univ.filter (fun x : ZMod N => x ∉ S)) = Sᶜ := by ext x; simp
    rw [this, Finset.card_compl, ZMod.card]
  have hS : S.card ≤ N := by
    have := Finset.card_le_univ S
    rwa [ZMod.card] at this
  have hlt : Module.finrank ℂ ({x : ZMod N // x ∉ S} → ℂ) <
      Module.finrank ℂ (degreeLT ℂ d × degreeLT ℂ n2) := by
    rw [Module.finrank_fintype_fun_eq_card, hc, Module.finrank_prod, finrank_degreeLT,
      finrank_degreeLT]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt
  obtain ⟨⟨p, q⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨p, q, mem_degreeLT.1 p.2, mem_degreeLT.1 q.2, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hne
    ext1
    · exact Subtype.ext h.1
    · exact Subtype.ext h.2
  · intro x hx
    have h1 : Φ (p, q) = 0 := by simpa using hmem
    exact congrFun h1 ⟨x, hx⟩

lemma eq_zero_of_vanish (p : ℂ[X]) (hp : p.degree < N) (h : ∀ x : ZMod N, p.eval (e x) = 0) :
    p = 0 := by
  classical
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (univ : Finset (ZMod N))
    (e_inj.injOn) ?_ (fun x _ => h x)
  rw [Finset.card_univ, ZMod.card]; exact hp

lemma sum_sq_add (X Z : ZMod N → ℂ) (h : ∑ x, X x * conj (Z x) = 0) :
    ∑ x, ‖X x + Z x‖ ^ 2 = ∑ x, ‖X x‖ ^ 2 + ∑ x, ‖Z x‖ ^ 2 := by
  have h1 : ∀ x, ‖X x + Z x‖ ^ 2 = ‖X x‖ ^ 2 + ‖Z x‖ ^ 2 + 2 * (X x * conj (Z x)).re := by
    intro x
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Complex.re_sum, h]
  simp

/-- The dimension count with a multiplier of positive degree `k`.
Testing on the first `k + 1` points gives the factor `2(k + 1) / (2k + 3) < 1`. -/
theorem key_of_degree (k : ℕ) (hk : 1 ≤ k) (hN : k < N) (a : ℂ) (Wp Wm : ZMod N → ℝ) (hWp : ∀ x, 0 < Wp x)
    (hWm : ∀ x, 0 < Wm x) (κ : ℝ) (hκ : 0 < κ)
    (hrel : ∀ x, Wm x * ‖e x - a‖ ^ k = κ * Wp x)
    (H : ℝ) (hH : 1 ≤ H)
    (hp1 : ∀ x, Wp (x + 1) ≤ H * Wp x) (hp2 : ∀ x, Wp x ≤ H * Wp (x + 1))
    (hm1 : ∀ x, Wm (x + 1) ≤ H * Wm x) (hm2 : ∀ x, Wm x ≤ H * Wm (x + 1))
    (δ : ℝ) (hδ : 0 < δ) (hδH : H ^ (4 * k) * δ ≤ 1 / (2 * (k : ℝ) + 3)) :
    ∃ d, d ≤ N ∧ ¬ Small d Wp δ ∧ ¬ Small (N - d) (fun x => (Wm x)⁻¹) δ := by
  classical
  by_contra hcon
  push Not at hcon
  have hH0 : 0 < H := by linarith
  have hδ1 : δ < 1 := by
    have h1 : (1 : ℝ) ≤ H ^ (4 * k) := one_le_pow₀ hH
    have h2 : 1 / (2 * (k : ℝ) + 3) < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact lt_of_le_of_lt ((le_mul_of_one_le_left hδ.le h1).trans hδH) h2
  have hex : ∃ d, ¬ Small d Wp δ := ⟨N, not_small_top (hWp 0) hδ1⟩
  have h0 := Nat.find_spec hex
  have hle : Nat.find hex ≤ N := Nat.find_min' hex (not_small_top (hWp 0) hδ1)
  have hne : Nat.find hex ≠ 0 := by
    intro h; rw [h] at h0; exact h0 small_zero
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hsd : Small d Wp δ := by
    by_contra h
    exact Nat.find_min hex (by omega) h
  rw [hd] at h0 hle
  have hS := hcon (d + 1) hle h0
  have hS2 : Small (N - (d + k)) (fun x => (Wm x)⁻¹) δ := hS.mono (by omega)
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = N - (d + k) := ⟨_, rfl⟩
  rw [← hn2] at hS2
  let S : Finset (ZMod N) := univ.filter (fun x : ZMod N => x.val < k + 1)
  have hcS : S.card = k + 1 := card_initial_segment _ (by omega)
  obtain ⟨p, q, hp, hq, hpq, hoff⟩ := exists_pq d n2 (fun x => (Wm x : ℂ) * (e x - a) ^ k)
    (fun x => ((Wm x)⁻¹ : ℂ) * e x ^ (N - n2)) S (by omega)
  let X : ZMod N → ℂ := fun x => (Wm x : ℂ) * (e x - a) ^ k * p.eval (e x)
  let Z : ZMod N → ℂ := fun x => ((Wm x)⁻¹ : ℂ) * e x ^ (N - n2) * q.eval (e x)
  have hXn : ∀ x, ‖X x‖ ^ 2 = κ ^ 2 * (‖p.eval (e x)‖ ^ 2 * Wp x ^ 2) := by
    intro x
    have h1 : ‖X x‖ = κ * Wp x * ‖p.eval (e x)‖ := by
      simp only [X, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hWm x)]
      rw [hrel x]
    rw [h1]; ring
  have hZn : ∀ x, ‖Z x‖ ^ 2 = ‖q.eval (e x)‖ ^ 2 * ((Wm x)⁻¹) ^ 2 := by
    intro x
    have h1 : ‖Z x‖ = (Wm x)⁻¹ * ‖q.eval (e x)‖ := by
      simp only [Z, norm_mul, norm_pow, norm_e, one_pow, mul_one, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hWm x)]
    rw [h1]; ring
  have horth : ∑ x, X x * conj (Z x) = 0 := by
    rcases Nat.eq_zero_or_pos n2 with h | h
    · have hq0 : q = 0 := by
        rw [← Polynomial.degree_eq_bot]
        rw [h] at hq
        simpa using hq
      simp [Z, hq0]
    · have h1 : ∀ x, X x * conj (Z x) =
          ((Polynomial.X - C a) ^ k * p).eval (e x) * conj (e x ^ (N - n2) * q.eval (e x)) := by
        intro x
        have h2 : (Wm x : ℂ) ≠ 0 := by exact_mod_cast (hWm x).ne'
        simp only [X, Z, map_mul, map_inv₀, Complex.conj_ofReal, eval_mul, eval_pow, eval_sub,
          eval_X, eval_C]
        field_simp
      rw [Finset.sum_congr rfl (fun x _ => h1 x)]
      refine orth _ q (N - n2) (by omega) ?_ ?_
      · by_cases hp0 : p = 0
        · rw [hp0, mul_zero, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_mul, Polynomial.degree_pow, Polynomial.degree_X_sub_C,
            Polynomial.degree_eq_natDegree hp0]
          have h3 : p.natDegree < d := (natDegree_lt_iff_degree_lt hp0).2 hp
          have h4 : k + p.natDegree < N - n2 := by omega
          have h5 : k • (1 : WithBot ℕ) + (p.natDegree : WithBot ℕ)
              = ((k + p.natDegree : ℕ) : WithBot ℕ) := by
            rw [nsmul_eq_mul, mul_one]
            push_cast
            rfl
          rw [h5]
          exact_mod_cast h4
      · have h6 : N - (N - n2) = n2 := by omega
        rw [h6]; exact hq
  have hsum := sum_sq_add X Z horth
  have hXS : ∀ x ∈ S, ‖X x‖ ^ 2 ≤ (1 / (2 * (k : ℝ) + 3)) * ∑ x, ‖X x‖ ^ 2 := by
    intro x hx
    have hxk : x.val < k + 1 := by simpa [S] using hx
    have h1 := hsd.shift hδ.le (fun x => (hWp x).le) hH hp1 hp2 p hp x.val
    rw [ZMod.natCast_zmod_val] at h1
    have h2 : H ^ (4 * x.val) * δ ≤ 1 / (2 * (k : ℝ) + 3) := by
      refine le_trans ?_ hδH
      have : H ^ (4 * x.val) ≤ H ^ (4 * k) := pow_le_pow_right₀ hH (by omega)
      gcongr
    have h3 : 0 ≤ ∑ x : ZMod N, ‖p.eval (e x)‖ ^ 2 * Wp x ^ 2 :=
      Finset.sum_nonneg fun x _ => by positivity
    simp only [hXn, ← Finset.mul_sum]
    calc κ ^ 2 * (‖p.eval (e x)‖ ^ 2 * Wp x ^ 2)
        ≤ κ ^ 2 * (H ^ (4 * x.val) * δ * ∑ x : ZMod N, ‖p.eval (e x)‖ ^ 2 * Wp x ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ κ ^ 2 * (1 / (2 * (k : ℝ) + 3) * ∑ x : ZMod N, ‖p.eval (e x)‖ ^ 2 * Wp x ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) (by positivity)
      _ = _ := by ring
  have hZS : ∀ x ∈ S, ‖Z x‖ ^ 2 ≤ (1 / (2 * (k : ℝ) + 3)) * ∑ x, ‖Z x‖ ^ 2 := by
    intro x hx
    have hxk : x.val < k + 1 := by simpa [S] using hx
    have hi1 : ∀ x, (Wm (x + 1))⁻¹ ≤ H * (Wm x)⁻¹ := by
      intro x
      have h1 := hm2 x
      have h2 := hWm x
      have h3 := hWm (x + 1)
      rw [inv_le_iff_one_le_mul₀ h3]
      rw [mul_assoc, mul_comm (Wm x)⁻¹, ← mul_assoc, ← div_eq_mul_inv, one_le_div h2]
      exact h1
    have hi2 : ∀ x, (Wm x)⁻¹ ≤ H * (Wm (x + 1))⁻¹ := by
      intro x
      have h1 := hm1 x
      have h2 := hWm x
      have h3 := hWm (x + 1)
      rw [inv_le_iff_one_le_mul₀ h2]
      rw [mul_assoc, mul_comm (Wm (x + 1))⁻¹, ← mul_assoc, ← div_eq_mul_inv, one_le_div h3]
      exact h1
    have h1 := hS2.shift hδ.le (fun x => (inv_pos.2 (hWm x)).le) hH hi1 hi2 q hq x.val
    rw [ZMod.natCast_zmod_val] at h1
    have h2 : H ^ (4 * x.val) * δ ≤ 1 / (2 * (k : ℝ) + 3) := by
      refine le_trans ?_ hδH
      have : H ^ (4 * x.val) ≤ H ^ (4 * k) := pow_le_pow_right₀ hH (by omega)
      gcongr
    have h3 : 0 ≤ ∑ x : ZMod N, ‖q.eval (e x)‖ ^ 2 * ((Wm x)⁻¹) ^ 2 :=
      Finset.sum_nonneg fun x _ => by positivity
    simp only [hZn]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)
  have hoff' : ∀ x, x ∉ S → X x + Z x = 0 := fun x hx => hoff x hx
  have hle2 : ∑ x, ‖X x + Z x‖ ^ 2 ≤ (2 * (k + 1) / (2 * (k : ℝ) + 3)) * (∑ x, ‖X x‖ ^ 2 + ∑ x, ‖Z x‖ ^ 2) := by
    have h1 : ∑ x, ‖X x + Z x‖ ^ 2 = ∑ x ∈ S, ‖X x + Z x‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      rw [hoff' x hx]; simp
    rw [h1]
    have h2 : ∀ x ∈ S, ‖X x + Z x‖ ^ 2 ≤ (2 / (2 * (k : ℝ) + 3)) * (∑ x, ‖X x‖ ^ 2 + ∑ x, ‖Z x‖ ^ 2) := by
      intro x hx
      have h3 := hXS x hx
      have h4 := hZS x hx
      have h5 : ‖X x + Z x‖ ^ 2 ≤ (‖X x‖ + ‖Z x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      simp only [div_eq_mul_inv] at h3 h4 ⊢
      linarith only [h3, h4, h5, sq_nonneg (‖X x‖ - ‖Z x‖)]
    calc ∑ x ∈ S, ‖X x + Z x‖ ^ 2
        ≤ ∑ _x ∈ S, (2 / (2 * (k : ℝ) + 3)) * (∑ x, ‖X x‖ ^ 2 + ∑ x, ‖Z x‖ ^ 2) := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, hcS]; simp only [nsmul_eq_mul]; push_cast; ring
  have hX0 : 0 ≤ ∑ x, ‖X x‖ ^ 2 := Finset.sum_nonneg fun x _ => by positivity
  have hZ0 : 0 ≤ ∑ x, ‖Z x‖ ^ 2 := Finset.sum_nonneg fun x _ => by positivity
  rw [hsum, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hle2
  have hX1 : ∑ x, ‖X x‖ ^ 2 = 0 := by linarith
  have hZ1 : ∑ x, ‖Z x‖ ^ 2 = 0 := by linarith
  have hdN : d < N := by omega
  rcases hpq with h | h
  · apply h
    refine eq_zero_of_vanish p (hp.trans (by exact_mod_cast hdN)) fun x => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by positivity)).1 hX1 x (mem_univ x)
    rw [hXn] at h1
    have h2 := hWp x
    have h3 : ‖p.eval (e x)‖ ^ 2 = 0 := by
      by_contra h4
      have h5 : 0 < ‖p.eval (e x)‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h4)
      have : 0 < κ ^ 2 * (‖p.eval (e x)‖ ^ 2 * Wp x ^ 2) := by positivity
      linarith
    simpa using h3
  · apply h
    have hn2N : n2 < N := by omega
    refine eq_zero_of_vanish q (hq.trans (by exact_mod_cast hn2N)) fun x => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by positivity)).1 hZ1 x (mem_univ x)
    rw [hZn] at h1
    have h2 := inv_pos.2 (hWm x)
    have h3 : ‖q.eval (e x)‖ ^ 2 = 0 := by
      by_contra h4
      have h5 : 0 < ‖q.eval (e x)‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h4)
      have : 0 < ‖q.eval (e x)‖ ^ 2 * ((Wm x)⁻¹) ^ 2 := by positivity
      linarith
    simpa using h3

/-- The quartic case of the finite-dimensional argument. -/
theorem key (hN : 8 ≤ N) (a : ℂ) (Wp Wm : ZMod N → ℝ) (hWp : ∀ x, 0 < Wp x)
    (hWm : ∀ x, 0 < Wm x) (κ : ℝ) (hκ : 0 < κ)
    (hrel : ∀ x, Wm x * ‖e x - a‖ ^ 4 = κ * Wp x)
    (H : ℝ) (hH : 1 ≤ H)
    (hp1 : ∀ x, Wp (x + 1) ≤ H * Wp x) (hp2 : ∀ x, Wp x ≤ H * Wp (x + 1))
    (hm1 : ∀ x, Wm (x + 1) ≤ H * Wm x) (hm2 : ∀ x, Wm x ≤ H * Wm (x + 1))
    (δ : ℝ) (hδ : 0 < δ) (hδH : H ^ 16 * δ ≤ 1 / 11) :
    ∃ d, d ≤ N ∧ ¬ Small d Wp δ ∧ ¬ Small (N - d) (fun x => (Wm x)⁻¹) δ := by
  refine key_of_degree 4 (by decide) (by omega) a Wp Wm hWp hWm κ hκ hrel H hH
    hp1 hp2 hm1 hm2 δ hδ ?_
  norm_num
  exact hδH

/-- **Lemma 8.** With weights `Wp = exp u₊` and `Wm = exp u₋`, both failures of smallness
have witnesses. The second witness annihilates every polynomial of degree less than `d`
under the Hermitian pairing, which places it in the orthogonal complement of `V_d`. -/
theorem non_small_pair (hN : 8 ≤ N) (a : ℂ) (Wp Wm : ZMod N → ℝ) (hWp : ∀ x, 0 < Wp x)
    (hWm : ∀ x, 0 < Wm x) (κ : ℝ) (hκ : 0 < κ)
    (hrel : ∀ x, Wm x * ‖e x - a‖ ^ 4 = κ * Wp x)
    (H : ℝ) (hH : 1 ≤ H)
    (hp1 : ∀ x, Wp (x + 1) ≤ H * Wp x) (hp2 : ∀ x, Wp x ≤ H * Wp (x + 1))
    (hm1 : ∀ x, Wm (x + 1) ≤ H * Wm x) (hm2 : ∀ x, Wm x ≤ H * Wm (x + 1))
    (δ : ℝ) (hδ : 0 < δ) (hδH : H ^ 16 * δ ≤ 1 / 11) :
    ∃ d : ℕ, d ≤ N ∧
      (∃ P : ℂ[X], P.degree < d ∧
        δ * (∑ x, ‖P.eval (e x)‖ ^ 2 * Wp x ^ 2) < ‖P.eval (e (0 : ZMod N))‖ ^ 2 * Wp 0 ^ 2) ∧
      (∃ h : ZMod N → ℂ, (∀ P : ℂ[X], P.degree < d → ∑ x, P.eval (e x) * conj (h x) = 0) ∧
        δ * (∑ x, ‖h x‖ ^ 2 * (Wm x)⁻¹ ^ 2) < ‖h 0‖ ^ 2 * (Wm 0)⁻¹ ^ 2) := by
  obtain ⟨d, hd, hP, hQ⟩ :=
    key hN a Wp Wm hWp hWm κ hκ hrel H hH hp1 hp2 hm1 hm2 δ hδ hδH
  unfold Small at hP hQ
  push Not at hP hQ
  obtain ⟨Q, hQd, hQ⟩ := hQ
  refine ⟨d, hd, hP, fun x => e x ^ d * Q.eval (e x), fun P hPd => orth P Q d hd hPd hQd, ?_⟩
  simpa only [norm_mul, norm_pow, norm_e, one_pow, one_mul] using hQ

end TI

end
end

/-! ### Part 3 -/
section
open scoped BigOperators ComplexConjugate
open Finset Filter Topology Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace TI

section dist
variable {N : ℕ} [NeZero N]

/-- the point `a = 1 + 4 / N` -/
def aa (N : ℕ) : ℝ := 1 + 4 / N

/-- `r x = |e x - a| / |1 - a|` -/
def rr (x : ZMod N) : ℝ := ‖e x - (aa N : ℂ)‖ / (4 / N)

lemma N_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

lemma dist_ge (x : ZMod N) : 4 / (N : ℝ) ≤ ‖e x - (aa N : ℂ)‖ := by
  have hN := N_pos (N := N)
  have h1 : ‖(aa N : ℂ)‖ = 1 + 4 / N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos]; rfl
    unfold aa; positivity
  have h2 := norm_sub_norm_le (aa N : ℂ) (e x)
  rw [h1, norm_e, norm_sub_rev] at h2
  linarith

lemma rr_ge_one (x : ZMod N) : 1 ≤ rr x := by
  have hN := N_pos (N := N)
  unfold rr
  rw [one_le_div (by positivity)]
  exact dist_ge x

lemma rr_pos (x : ZMod N) : 0 < rr x := lt_of_lt_of_le one_pos (rr_ge_one x)

lemma norm_e_one_sub : ‖e (1 : ZMod N) - 1‖ ≤ 2 * Real.pi / N := by
  have hN := N_pos (N := N)
  have h1 : e (1 : ZMod N) = Complex.exp (Complex.I * ((2 * Real.pi / N : ℝ) : ℂ)) := by
    have := ZMod.stdAddChar_coe (N := N) 1
    unfold e
    rw [Int.cast_one] at this
    rw [this]
    congr 1
    push_cast
    ring
  rw [h1]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- Chord length before replacing π by an integer upper bound. -/
lemma dist_step_pi (x : ZMod N) : ‖e (x + 1) - e x‖ ≤ 2 * Real.pi / N := by
  have h1 : e (x + 1) - e x = e x * (e (1 : ZMod N) - 1) := by rw [e_add]; ring
  rw [h1, norm_mul, norm_e, one_mul]
  exact norm_e_one_sub

/-- The two neighboring radius ratios, before taking logarithms. -/
lemma rr_step_pi (x : ZMod N) :
    rr (x + 1) ≤ (1 + Real.pi / 2) * rr x ∧ rr x ≤ (1 + Real.pi / 2) * rr (x + 1) := by
  have hN := N_pos (N := N)
  have step (u v : ZMod N) (h : ‖e u - e v‖ ≤ 2 * Real.pi / N) :
      rr u ≤ (1 + Real.pi / 2) * rr v := by
    unfold rr
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      ‖e u - (aa N : ℂ)‖ ≤ ‖e u - e v‖ + ‖e v - (aa N : ℂ)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (e u) (e v) (aa N : ℂ)
      _ ≤ 2 * Real.pi / N + ‖e v - (aa N : ℂ)‖ := by gcongr
      _ = Real.pi / 2 * (4 / N) + ‖e v - (aa N : ℂ)‖ := by ring
      _ ≤ Real.pi / 2 * ‖e v - (aa N : ℂ)‖ + ‖e v - (aa N : ℂ)‖ := by
        gcongr
        exact dist_ge v
      _ = _ := by ring
  exact ⟨step _ _ (dist_step_pi x), step _ _ (by rw [norm_sub_rev]; exact dist_step_pi x)⟩

/-- Squaring the two radius bounds costs a factor of at most `exp 2`. -/
lemma rr_sq_step (x : ZMod N) :
    rr (x + 1) ^ 2 ≤ Real.exp 2 * rr x ^ 2 ∧ rr x ^ 2 ≤ Real.exp 2 * rr (x + 1) ^ 2 := by
  have hπ : 1 + Real.pi / 2 < Real.exp 1 := by
    linarith [Real.pi_lt_d2, Real.exp_one_gt_d9]
  have step (u v : ZMod N) (h : rr u ≤ (1 + Real.pi / 2) * rr v) :
      rr u ^ 2 ≤ Real.exp 2 * rr v ^ 2 := by
    have h' := h.trans (mul_le_mul_of_nonneg_right hπ.le (rr_pos v).le)
    have he : Real.exp 1 ^ 2 = Real.exp 2 := by rw [pow_two, ← Real.exp_add]; norm_num
    simpa only [mul_pow, he] using pow_le_pow_left₀ (rr_pos u).le h' 2
  exact ⟨step _ _ (rr_step_pi x).1, step _ _ (rr_step_pi x).2⟩

lemma dist_step (x : ZMod N) : ‖e (x + 1) - e x‖ ≤ 2 * (4 / N) := by
  have hN := N_pos (N := N)
  refine (dist_step_pi x).trans ?_
  rw [← mul_div_assoc]
  gcongr
  have := Real.pi_lt_four
  linarith

lemma rr_step1 (x : ZMod N) : rr (x + 1) ≤ 3 * rr x := by
  have hN := N_pos (N := N)
  unfold rr
  rw [← mul_div_assoc]
  gcongr
  have h1 := dist_step x
  have h2 := dist_ge x
  have h3 : ‖e (x + 1) - (aa N : ℂ)‖ ≤ ‖e (x + 1) - e x‖ + ‖e x - (aa N : ℂ)‖ := by
    have : e (x + 1) - (aa N : ℂ) = (e (x + 1) - e x) + (e x - (aa N : ℂ)) := by ring
    rw [this]; exact norm_add_le _ _
  linarith

lemma rr_step2 (x : ZMod N) : rr x ≤ 3 * rr (x + 1) := by
  have hN := N_pos (N := N)
  unfold rr
  rw [← mul_div_assoc]
  gcongr
  have h1 := dist_step x
  have h2 := dist_ge (x + 1)
  have h3 : ‖e x - (aa N : ℂ)‖ ≤ ‖e (x + 1) - e x‖ + ‖e (x + 1) - (aa N : ℂ)‖ := by
    have : e x - (aa N : ℂ) = -(e (x + 1) - e x) + (e (x + 1) - (aa N : ℂ)) := by ring
    rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

lemma rr_zero : rr (0 : ZMod N) = 1 := by
  have hN := N_pos (N := N)
  unfold rr aa
  rw [e_zero]
  have : (1 : ℂ) - ((1 + 4 / N : ℝ) : ℂ) = ((-(4 / N) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
    div_self (by positivity)]

/-- growth of the multiplier -/
lemma rr_growth (n : ℤ) (hn : 2 * |n| ≤ (N : ℤ)) :
    1 + (n : ℝ) ^ 2 ≤ rr ((n : ℤ) : ZMod N) ^ 2 := by
  have hN := N_pos (N := N)
  have hpi := Real.pi_pos
  let θ : ℝ := 2 * Real.pi * n / N
  have h1 : e ((n : ℤ) : ZMod N) = Complex.exp (θ * Complex.I) := by
    unfold e
    rw [ZMod.stdAddChar_coe]
    congr 1
    simp only [θ]
    push_cast
    ring
  have h2 : ‖e ((n : ℤ) : ZMod N) - (aa N : ℂ)‖ ^ 2 = 1 + (aa N) ^ 2 - 2 * (aa N) * Real.cos θ := by
    rw [Complex.sq_norm, Complex.normSq_sub, h1, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, Complex.conj_ofReal, Complex.normSq_ofReal]
    rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    ring
  have hn' : 2 * |(n : ℝ)| ≤ N := by exact_mod_cast hn
  have h3 : |θ| ≤ Real.pi := by
    simp only [θ]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos hN, abs_two, div_le_iff₀ hN]
    nlinarith
  have h4 := Real.cos_le_one_sub_mul_cos_sq h3
  have h5 : 2 / Real.pi ^ 2 * θ ^ 2 = 8 * (n : ℝ) ^ 2 / N ^ 2 := by
    simp only [θ]
    field_simp
    ring
  rw [h5] at h4
  have ha : 1 ≤ aa N := by
    unfold aa
    have : 0 < 4 / (N : ℝ) := by positivity
    linarith
  have h6 : (4 / (N : ℝ)) ^ 2 * (1 + (n : ℝ) ^ 2) ≤ ‖e ((n : ℤ) : ZMod N) - (aa N : ℂ)‖ ^ 2 := by
    rw [h2]
    have h7 : 0 ≤ 8 * (n : ℝ) ^ 2 / N ^ 2 := by positivity
    have h8 : (4 / (N : ℝ)) ^ 2 * (1 + (n : ℝ) ^ 2) = (aa N - 1) ^ 2 + 2 * (8 * (n : ℝ) ^ 2 / N ^ 2) := by
      unfold aa
      field_simp
      ring
    rw [h8]
    nlinarith
  unfold rr
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

end dist

section tri

/-- triangle wave on `ZMod (4 * M)` -/
def tri (M : ℕ) (x : ZMod (4 * M)) : ℤ :=
  if x.val ≤ M then (x.val : ℤ) else if x.val ≤ 3 * M then 2 * M - x.val else x.val - 4 * M

lemma tri_step (M : ℕ) (hM : 2 ≤ M) (x : ZMod (4 * M)) :
    tri M (x + 1) = tri M x + 1 ∨ tri M (x + 1) = tri M x - 1 := by
  have : NeZero (4 * M) := ⟨by omega⟩
  have : Fact (1 < 4 * M) := ⟨by omega⟩
  have hx := ZMod.val_lt x
  have h1 : (1 : ZMod (4 * M)).val = 1 := ZMod.val_one _
  by_cases h : x.val + 1 < 4 * M
  · have h2 : (x + 1).val = x.val + 1 := by
      rw [ZMod.val_add_of_lt (by rw [h1]; exact h), h1]
    unfold tri
    rw [h2]
    split_ifs <;> push_cast <;> omega
  · have h2 : (x + 1).val = 0 := by
      rw [ZMod.val_add, h1]
      have : x.val + 1 = 4 * M := by omega
      rw [this, Nat.mod_self]
    unfold tri
    rw [h2]
    split_ifs <;> push_cast <;> omega

lemma val_cast_nonneg (M : ℕ) (hM : 2 ≤ M) (n : ℤ) (h0 : 0 ≤ n) (h1 : n < 4 * M) :
    (((n : ℤ) : ZMod (4 * M)).val : ℤ) = n := by
  have : NeZero (4 * M) := ⟨by omega⟩
  rw [ZMod.val_intCast]
  apply Int.emod_eq_of_lt h0
  push_cast; exact h1

lemma tri_cast (M : ℕ) (hM : 2 ≤ M) (n : ℤ) (hn : |n| ≤ M) : tri M ((n : ℤ) : ZMod (4 * M)) = n := by
  have : NeZero (4 * M) := ⟨by omega⟩
  rw [abs_le] at hn
  rcases le_or_gt 0 n with h | h
  · have h1 := val_cast_nonneg M hM n h (by omega)
    unfold tri
    split_ifs <;> omega
  · have h2 : ((n : ℤ) : ZMod (4 * M)) = ((n + 4 * M : ℤ) : ZMod (4 * M)) := by
      have h3 : ((4 * M : ℕ) : ZMod (4 * M)) = 0 := ZMod.natCast_self _
      push_cast at h3 ⊢
      rw [h3, add_zero]
    have h1 := val_cast_nonneg M hM (n + 4 * M) (by omega) (by omega)
    rw [h2]
    unfold tri
    split_ifs <;> omega

lemma tri_zero (M : ℕ) (hM : 2 ≤ M) : tri M (0 : ZMod (4 * M)) = 0 := by
  have := tri_cast M hM 0 (by simp)
  simpa using this

lemma sum_Ico_zmod (M : ℕ) (hM : 2 ≤ M) [NeZero (4 * M)] (g : ZMod (4 * M) → ℂ) :
    ∑ n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M), g ((n : ℤ) : ZMod (4 * M)) = ∑ x, g x := by
  classical
  refine Finset.sum_bij (fun (n : ℤ) _ => ((n : ℤ) : ZMod (4 * M))) (fun _ _ => mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro a ha b hb hab
    rw [Finset.mem_Ico] at ha hb
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have h1 : b - a = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hab ?_
      rw [abs_lt]; push_cast; constructor <;> omega
    omega
  · intro x _
    have hx := ZMod.val_lt x
    have h4 : ((4 * M : ℕ) : ZMod (4 * M)) = 0 := ZMod.natCast_self _
    have hv : ((x.val : ℕ) : ZMod (4 * M)) = x := ZMod.natCast_zmod_val x
    by_cases h : x.val < 2 * M
    · refine ⟨(x.val : ℤ), ?_, ?_⟩
      · rw [Finset.mem_Ico]
        have hp : (0 : ℤ) < 2 * M := by
          exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (lt_of_lt_of_le (by decide : 0 < 2) hM)
        exact ⟨(neg_lt_zero.mpr hp).le.trans (Int.natCast_nonneg _), by exact_mod_cast h⟩
      · rw [Int.cast_natCast]; exact hv
    · refine ⟨(x.val : ℤ) - 4 * M, ?_, ?_⟩
      · rw [Finset.mem_Ico]; constructor <;> omega
      · push_cast at h4 ⊢
        rw [h4, sub_zero]; exact hv

end tri

end TI

end
end

/-! ### Part 4 -/
section
open scoped BigOperators ComplexConjugate
open Finset Filter Topology Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace TI

lemma iter_int {N : ℕ} [NeZero N] {W : ZMod N → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (h1 : ∀ x, W (x + 1) ≤ C * W x) (h2 : ∀ x, W x ≤ C * W (x + 1)) (m : ℤ) (x : ZMod N) :
    W (x + (m : ZMod N)) ≤ C ^ m.natAbs * W x := by
  rcases le_or_gt 0 m with h | h
  · have h3 : (m : ZMod N) = ((m.natAbs : ℕ) : ZMod N) := by
      have : m = (m.natAbs : ℤ) := by omega
      conv_lhs => rw [this]
      rw [Int.cast_natCast]
    rw [h3]
    exact iter_le hC h1 _ x
  · have h3 : (m : ZMod N) = -((m.natAbs : ℕ) : ZMod N) := by
      have : m = -(m.natAbs : ℤ) := by omega
      conv_lhs => rw [this]
      rw [Int.cast_neg, Int.cast_natCast]
    have h4 := iter_ge hC h2 m.natAbs (x + (m : ZMod N))
    rw [h3] at h4 ⊢
    simpa using h4

/-- Multiplying a low-frequency polynomial of degree below `d` by a second of degree
below `N - d` and the first character produces no constant frequency. -/
lemma sum_first_char_mul {N : ℕ} [NeZero N] (P Q : ℂ[X]) (d : ℕ) (hd : d ≤ N)
    (hP : P.degree < d) (hQ : Q.degree < ((N - d : ℕ) : WithBot ℕ)) :
    ∑ x : ZMod N, e x * P.eval (e x) * Q.eval (e x) = 0 := by
  by_cases hP0 : P = 0
  · simp [hP0]
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hP' := (natDegree_lt_iff_degree_lt hP0).2 hP
  have hQ' := (natDegree_lt_iff_degree_lt hQ0).2 hQ
  have h1 (x : ZMod N) : e x * P.eval (e x) * Q.eval (e x) =
      ∑ i ∈ range d, ∑ j ∈ range (N - d),
        (P.coeff i * Q.coeff j) * (e x ^ (1 + i + j) * conj (e x ^ 0)) := by
    rw [eval_eq_sum_range' hP', Finset.mul_sum, eval_eq_sum_range' hQ', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [pow_add, pow_zero, pow_one, map_one]
    ring
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  rw [← Finset.mul_sum, sum_mono (1 + i + j) 0 (by omega) (by omega) (by omega), mul_zero]

/-- The square of the phase shifts the product of the two spectra to frequencies
`1, ..., N - 1`. Only the square must descend from the integers to the finite cycle. -/
lemma phase_of_degree (N : ℕ) [NeZero N] (d : ℕ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ n : ℤ, (a ^ n) ^ 2 * e (n : ZMod N) ^ d = e (n : ZMod N) := by
  let z := e (1 : ZMod N)
  have hz : ‖z‖ = 1 := norm_e _
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z / z ^ d) (show 0 < (2 : ℕ) by decide)
  have ha1 : ‖a‖ = 1 := by
    have hsq : ‖a‖ ^ 2 = 1 := by rw [← norm_pow, ha, norm_div, norm_pow, hz, one_pow, div_one]
    nlinarith [norm_nonneg a]
  refine ⟨a, ha1, fun n => ?_⟩
  have he : z ^ n = e (n : ZMod N) := by
    unfold z e
    rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_one]
  have hp (w : ℂ) (r : ℕ) : (w ^ r) ^ n = (w ^ n) ^ r := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast]
  have h : a ^ 2 * z ^ d = z := by rw [ha, div_mul_cancel₀ _ (pow_ne_zero d hz0)]
  simpa only [mul_zpow, hp, he] using congrArg (fun w : ℂ => w ^ n) h

/-- Taking real parts preserves vanishing correlation when both the Hermitian
and the phase-twisted bilinear sums vanish. -/
lemma real_corr_of_phase (s : Finset ℤ) (F Y : ℤ → ℂ) (a : ℂ) (ha : ‖a‖ = 1) (m : ℤ)
    (hHerm : ∑ n ∈ s, F n * conj (Y (n + m)) = 0)
    (hBilin : ∑ n ∈ s, (a ^ n) ^ 2 * F n * Y (n + m) = 0) :
    ∑ n ∈ s, (a ^ n * F n).re * (a ^ (n + m) * Y (n + m)).re = 0 := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have hp (z w : ℂ) : 2 * (z.re * w.re) = (z * conj w + z * w).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hterm (n : ℤ) :
      2 * ((a ^ n * F n).re * (a ^ (n + m) * Y (n + m)).re) =
      (conj (a ^ m) * (F n * conj (Y (n + m))) +
        a ^ m * ((a ^ n) ^ 2 * F n * Y (n + m))).re := by
    have hnorm : a ^ n * conj (a ^ n) = 1 := by
      rw [Complex.mul_conj', norm_zpow, ha, one_zpow]
      norm_num
    rw [hp, zpow_add₀ ha0, map_mul, map_mul]
    apply congrArg Complex.re
    linear_combination (conj (a ^ m) * F n * conj (Y (n + m))) * hnorm
  apply (mul_eq_zero.mp (show (2 : ℝ) * (∑ n ∈ s,
      (a ^ n * F n).re * (a ^ (n + m) * Y (n + m)).re) = 0 from ?_)).resolve_left two_ne_zero
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun n _ => hterm n), ← Complex.re_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hHerm, hBilin]
  simp

/-- The second, bilinear correlation of a normalized pair of complementary polynomials,
with the square of the phase inserted in the summand. -/
lemma twisted_corr (M : ℕ) (hM : 2 ≤ M) [NeZero (4 * M)] (P Q : ℂ[X]) (d : ℕ)
    (hd : d ≤ 4 * M) (hP : P.degree < d) (hQ : Q.degree < ((4 * M - d : ℕ) : WithBot ℕ))
    (P0 Q0 : ℂ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ m : ℤ,
      ∑ n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M),
        (a ^ n) ^ 2 * (P.eval (e (n : ZMod (4 * M))) / P0) *
          (e ((n + m : ℤ) : ZMod (4 * M)) ^ d * Q.eval (e ((n + m : ℤ) : ZMod (4 * M))) / Q0) = 0 := by
  obtain ⟨a, ha, ha2⟩ := phase_of_degree (4 * M) d
  refine ⟨a, ha, fun m => ?_⟩
  let b := e (m : ZMod (4 * M))
  let B := Q.comp (Polynomial.C b * X)
  have ht (n : ℤ) :
      (a ^ n) ^ 2 * (P.eval (e (n : ZMod (4 * M))) / P0) *
        (e ((n + m : ℤ) : ZMod (4 * M)) ^ d * Q.eval (e ((n + m : ℤ) : ZMod (4 * M))) / Q0) =
        (b ^ d / (P0 * Q0)) *
          (e (n : ZMod (4 * M)) * P.eval (e (n : ZMod (4 * M))) * B.eval (e (n : ZMod (4 * M)))) := by
    simp only [B, b, Int.cast_add, eval_shift, e_add, mul_pow, div_eq_mul_inv, mul_inv]
    linear_combination (e (m : ZMod (4 * M)) ^ d * P0⁻¹ * Q0⁻¹ *
      P.eval (e (n : ZMod (4 * M))) * Q.eval (e (n : ZMod (4 * M)) * e (m : ZMod (4 * M)))) *
      ha2 n
  have hs := sum_Ico_zmod M hM (fun x => e x * P.eval (e x) * B.eval (e x))
  have hB : B.degree < ((4 * M - d : ℕ) : WithBot ℕ) := degree_shift Q _ _ hQ
  rw [sum_first_char_mul P B d hd hP hB] at hs
  rw [Finset.sum_congr rfl (fun n _ => ht n), ← Finset.mul_sum, hs, mul_zero]

/-- The pair in the finite model, with a common bound `R` for the two squared radius ratios.
A second vanishing sum makes it possible to choose real sequences. -/
lemma finite_pair_of_ratio (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ) (hC : 1 ≤ C)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1))
    (R : ℝ) (hR : Real.exp 2 ≤ R) (K : ℝ) (hK : 0 < K)
    (hK2 : K ^ 2 = 11 * (R * C) ^ 16) (M : ℕ) (hM : 2 ≤ M) :
    ∃ F Y : ℤ → ℂ, F 0 = 1 ∧ Y 0 = 1 ∧
      (∀ n : ℤ, |n| ≤ M → ‖F n‖ * w n * (1 + (n : ℝ) ^ 2) ≤ K * w 0) ∧
      (∀ n : ℤ, |n| ≤ M → ‖Y n‖ * w 0 * (1 + (n : ℝ) ^ 2) ≤ K * w n) ∧
      (∀ m : ℤ, ∑ n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M), F n * conj (Y (n + m)) = 0) ∧
      (∀ m n : ℤ, n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M) →
        ‖F n * conj (Y (n + m))‖ ≤ K ^ 2 * C ^ m.natAbs * (1 / (1 + (n : ℝ) ^ 2))) ∧
      (∃ a : ℂ, ‖a‖ = 1 ∧ ∀ m : ℤ, ∑ n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M),
        (a ^ n) ^ 2 * F n * Y (n + m) = 0) := by
  classical
  have : NeZero (4 * M) := ⟨by omega⟩
  have hNpos := N_pos (N := 4 * M)
  let ω : ZMod (4 * M) → ℝ := fun x => w (tri M x)
  have hω : ∀ x, 0 < ω x := fun x => hw _
  have hω0 : ω 0 = w 0 := by simp only [ω]; rw [tri_zero M hM]
  have hω1 : ∀ x, ω (x + 1) ≤ C * ω x := by
    intro x
    simp only [ω]
    rcases tri_step M hM x with h | h
    · rw [h]; exact h1 _
    · rw [h]
      have := h2 (tri M x - 1)
      rwa [sub_add_cancel] at this
  have hω2 : ∀ x, ω x ≤ C * ω (x + 1) := by
    intro x
    simp only [ω]
    rcases tri_step M hM x with h | h
    · rw [h]; exact h2 _
    · rw [h]
      have := h1 (tri M x - 1)
      rwa [sub_add_cancel] at this
  have hC0 : 0 < C := by linarith
  let Wp : ZMod (4 * M) → ℝ := fun x => ω x * rr x ^ 2
  let Wm : ZMod (4 * M) → ℝ := fun x => ω x * (rr x ^ 2)⁻¹
  have hr : ∀ x : ZMod (4 * M), 0 < rr x := rr_pos
  have hR1 : 1 ≤ R := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 2)).trans hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hr1 : ∀ x : ZMod (4 * M), rr (x + 1) ^ 2 ≤ R * rr x ^ 2 := fun x =>
    (rr_sq_step x).1.trans (mul_le_mul_of_nonneg_right hR (sq_nonneg _))
  have hr2 : ∀ x : ZMod (4 * M), rr x ^ 2 ≤ R * rr (x + 1) ^ 2 := fun x =>
    (rr_sq_step x).2.trans (mul_le_mul_of_nonneg_right hR (sq_nonneg _))
  have hr1' : ∀ x : ZMod (4 * M), (rr (x + 1) ^ 2)⁻¹ ≤ R * (rr x ^ 2)⁻¹ := by
    intro x
    have h3 := hr x
    have h4 := hr (x + 1)
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_assoc, mul_comm (rr x ^ 2)⁻¹, ← mul_assoc,
      ← div_eq_mul_inv, one_le_div (by positivity)]
    exact hr2 x
  have hr2' : ∀ x : ZMod (4 * M), (rr x ^ 2)⁻¹ ≤ R * (rr (x + 1) ^ 2)⁻¹ := by
    intro x
    have h3 := hr x
    have h4 := hr (x + 1)
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_assoc, mul_comm (rr (x + 1) ^ 2)⁻¹,
      ← mul_assoc, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact hr1 x
  have hWp : ∀ x, 0 < Wp x := fun x => by
    have := hω x; have := hr x; simp only [Wp]; positivity
  have hWm : ∀ x, 0 < Wm x := fun x => by
    have := hω x; have := hr x; simp only [Wm]; positivity
  have comb : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ C * c → b ≤ R * d → a * b ≤ R * C * (c * d) := by
    intro a b c d ha hb hc hac hbd
    calc a * b ≤ (C * c) * (R * d) := mul_le_mul hac hbd hb (by positivity)
      _ = _ := by ring
  have hp1 : ∀ x, Wp (x + 1) ≤ R * C * Wp x := fun x =>
    comb _ _ _ _ (hω _).le (by positivity) (hω _).le (hω1 x) (hr1 x)
  have hp2 : ∀ x, Wp x ≤ R * C * Wp (x + 1) := fun x =>
    comb _ _ _ _ (hω _).le (by positivity) (hω _).le (hω2 x) (hr2 x)
  have hm1 : ∀ x, Wm (x + 1) ≤ R * C * Wm x := fun x =>
    comb _ _ _ _ (hω _).le (by positivity) (hω _).le (hω1 x) (hr1' x)
  have hm2 : ∀ x, Wm x ≤ R * C * Wm (x + 1) := fun x =>
    comb _ _ _ _ (hω _).le (by positivity) (hω _).le (hω2 x) (hr2' x)
  let δ : ℝ := 1 / (11 * (R * C) ^ 16)
  have hδ : 0 < δ := by simp only [δ]; positivity
  have hδK : δ * K ^ 2 = 1 := by simp only [δ]; rw [hK2]; field_simp
  obtain ⟨d, hdN, hP, hQ⟩ := key (N := 4 * M) (by omega) (aa (4 * M) : ℂ) Wp Wm hWp hWm
    ((4 / ((4 * M : ℕ) : ℝ)) ^ 4) (by positivity)
    (by
      intro x
      have h3 : ‖e x - (aa (4 * M) : ℂ)‖ = rr x * (4 / ((4 * M : ℕ) : ℝ)) := by
        unfold rr; field_simp
      have h4 := hr x
      rw [h3]
      simp only [Wp, Wm]
      field_simp)
    (R * C) (one_le_mul_of_one_le_of_one_le hR1 hC) hp1 hp2 hm1 hm2 δ hδ
    (by simp only [δ]; field_simp; norm_num)
  unfold Small at hP hQ
  push Not at hP hQ
  obtain ⟨P, hPd, hP⟩ := hP
  obtain ⟨Q, hQd, hQ⟩ := hQ
  -- values at 0
  have sumP : 0 ≤ ∑ x : ZMod (4 * M), ‖P.eval (e x)‖ ^ 2 * Wp x ^ 2 :=
    Finset.sum_nonneg fun x _ => by positivity
  have sumQ : 0 ≤ ∑ x : ZMod (4 * M), ‖Q.eval (e x)‖ ^ 2 * (Wm x)⁻¹ ^ 2 :=
    Finset.sum_nonneg fun x _ => by positivity
  obtain ⟨P0, hP0⟩ : ∃ P0, P0 = P.eval (e (0 : ZMod (4 * M))) := ⟨_, rfl⟩
  obtain ⟨Q0, hQ0⟩ : ∃ Q0, Q0 = Q.eval (e (0 : ZMod (4 * M))) := ⟨_, rfl⟩
  rw [← hP0] at hP
  rw [← hQ0] at hQ
  have hP0ne : P0 ≠ 0 := by
    intro h
    rw [h] at hP
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hP
    have := mul_nonneg hδ.le sumP
    linarith
  have hQ0ne : Q0 ≠ 0 := by
    intro h
    rw [h] at hQ
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hQ
    have := mul_nonneg hδ.le sumQ
    linarith
  have hP0pos : 0 < ‖P0‖ := norm_pos_iff.2 hP0ne
  have hQ0pos : 0 < ‖Q0‖ := norm_pos_iff.2 hQ0ne
  have hWp0 : Wp 0 = w 0 := by simp only [Wp]; rw [hω0, rr_zero]; ring
  have hWm0 : Wm 0 = w 0 := by simp only [Wm]; rw [hω0, rr_zero]; ring
  -- pointwise bounds
  have bd : ∀ (A B : ZMod (4 * M) → ℝ) (c : ℝ), (∀ x, 0 ≤ A x) → (∀ x, 0 ≤ B x) → 0 ≤ c →
      δ * ∑ x, A x ^ 2 * B x ^ 2 < c ^ 2 → ∀ x, A x * B x ≤ K * c := by
    intro A B c hA hB hc h x
    have h3 : A x ^ 2 * B x ^ 2 ≤ ∑ x, A x ^ 2 * B x ^ 2 :=
      Finset.single_le_sum (f := fun x => A x ^ 2 * B x ^ 2) (fun x _ => by positivity) (mem_univ x)
    have h4 : (A x * B x) ^ 2 ≤ (K * c) ^ 2 := by
      have h5 : δ * (A x ^ 2 * B x ^ 2) ≤ c ^ 2 := (mul_le_mul_of_nonneg_left h3 hδ.le).trans h.le
      calc (A x * B x) ^ 2 = (δ * K ^ 2) * (A x ^ 2 * B x ^ 2) := by rw [hδK]; ring
        _ = K ^ 2 * (δ * (A x ^ 2 * B x ^ 2)) := by ring
        _ ≤ K ^ 2 * c ^ 2 := by gcongr
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (mul_nonneg (hA x) (hB x)) (by positivity) two_ne_zero).1 h4
  have bP := bd (fun x => ‖P.eval (e x)‖) Wp (‖P0‖ * w 0) (fun x => norm_nonneg _)
    (fun x => (hWp x).le) (by have := hw 0; positivity) (by rw [mul_pow, ← hWp0]; exact hP)
  have bQ := bd (fun x => ‖Q.eval (e x)‖) (fun x => (Wm x)⁻¹) (‖Q0‖ * (w 0)⁻¹)
    (fun x => norm_nonneg _)
    (fun x => (inv_pos.2 (hWm x)).le) (by have := hw 0; positivity)
    (by rw [mul_pow, ← hWm0]; exact hQ)
  let f : ZMod (4 * M) → ℂ := fun x => P.eval (e x) / P0
  let y : ZMod (4 * M) → ℂ := fun x => e x ^ d * Q.eval (e x) / Q0
  have bf : ∀ x, ‖f x‖ * (ω x * rr x ^ 2) ≤ K * w 0 := by
    intro x
    have h3 := bP x
    simp only [f, norm_div, Wp] at h3 ⊢
    rw [div_mul_eq_mul_div, div_le_iff₀ hP0pos]
    calc _ ≤ _ := h3
      _ = _ := by ring
  have bye : ∀ x, ‖y x‖ * rr x ^ 2 * w 0 ≤ K * ω x := by
    intro x
    have h3 := bQ x
    have h4 := hω x
    have h5 := hr x
    have h6 := hw 0
    simp only [y, norm_div, norm_mul, norm_pow, norm_e, one_pow, one_mul, Wm] at h3 ⊢
    rw [mul_inv, inv_inv] at h3
    have h7 : ‖Q.eval (e x)‖ * rr x ^ 2 * w 0 ≤ K * ω x * ‖Q0‖ := by
      have h8 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ ω x * w 0)
      calc ‖Q.eval (e x)‖ * rr x ^ 2 * w 0
          = ‖Q.eval (e x)‖ * ((ω x)⁻¹ * rr x ^ 2) * (ω x * w 0) := by field_simp
        _ ≤ K * (‖Q0‖ * (w 0)⁻¹) * (ω x * w 0) := h8
        _ = _ := by field_simp
    calc ‖Q.eval (e x)‖ / ‖Q0‖ * rr x ^ 2 * w 0
        = (‖Q.eval (e x)‖ * rr x ^ 2 * w 0) / ‖Q0‖ := by ring
      _ ≤ (K * ω x * ‖Q0‖) / ‖Q0‖ := by gcongr
      _ = _ := by field_simp
  have horth : ∀ m : ZMod (4 * M), ∑ x, f x * conj (y (x + m)) = 0 := by
    intro m
    have h3 : ∀ x, f x * conj (y (x + m)) = (P0⁻¹ * conj (Q0⁻¹) * conj (e m ^ d)) *
        (P.eval (e x) * conj (e x ^ d * (Q.comp (Polynomial.C (e m) * X)).eval (e x))) := by
      intro x
      rw [eval_shift]
      simp only [f, y]
      rw [e_add x m]
      simp only [map_mul, map_pow, map_inv₀, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl (fun x _ => h3 x), ← Finset.mul_sum,
      orth P _ d hdN hPd (degree_shift Q _ _ hQd), mul_zero]
  have grow : ∀ n : ℤ, 2 * |n| ≤ 4 * M → 1 + (n : ℝ) ^ 2 ≤ rr ((n : ℤ) : ZMod (4 * M)) ^ 2 := by
    intro n hn
    exact rr_growth n (by push_cast; exact hn)
  refine ⟨fun n => f (n : ZMod (4 * M)), fun n => y (n : ZMod (4 * M)),
    ?_, ?_, ?_, ?_, ?_, ?_, twisted_corr M hM P Q d hdN hPd hQd P0 Q0⟩
  · simp only [f, Int.cast_zero]; rw [← hP0, div_self hP0ne]
  · simp only [y, Int.cast_zero]; rw [← hQ0, e_zero, one_pow, one_mul, div_self hQ0ne]
  · intro n hn
    have h3 := bf (n : ZMod (4 * M))
    have h4 : ω (n : ZMod (4 * M)) = w n := by simp only [ω]; rw [tri_cast M hM n hn]
    have h5 := grow n (by omega)
    rw [h4] at h3
    have h6 := hw n
    calc ‖f (n : ZMod (4 * M))‖ * w n * (1 + (n : ℝ) ^ 2)
        ≤ ‖f (n : ZMod (4 * M))‖ * w n * rr ((n : ℤ) : ZMod (4 * M)) ^ 2 := by gcongr
      _ = ‖f (n : ZMod (4 * M))‖ * (w n * rr ((n : ℤ) : ZMod (4 * M)) ^ 2) := by ring
      _ ≤ _ := h3
  · intro n hn
    have h3 := bye (n : ZMod (4 * M))
    have h4 : ω (n : ZMod (4 * M)) = w n := by simp only [ω]; rw [tri_cast M hM n hn]
    have h5 := grow n (by omega)
    rw [h4] at h3
    have h6 := hw 0
    calc ‖y (n : ZMod (4 * M))‖ * w 0 * (1 + (n : ℝ) ^ 2)
        ≤ ‖y (n : ZMod (4 * M))‖ * w 0 * rr ((n : ℤ) : ZMod (4 * M)) ^ 2 := by gcongr
      _ = ‖y (n : ZMod (4 * M))‖ * rr ((n : ℤ) : ZMod (4 * M)) ^ 2 * w 0 := by ring
      _ ≤ _ := h3
  · intro m
    have h3 := sum_Ico_zmod M hM (fun x => f x * conj (y (x + (m : ZMod (4 * M)))))
    rw [horth] at h3
    simpa only [Int.cast_add] using h3
  · intro m n hn
    rw [Finset.mem_Ico] at hn
    have h5 := grow n (by rw [← abs_two, ← abs_mul, abs_le]; constructor <;> omega)
    have h3 := bf (n : ZMod (4 * M))
    have h4 := bye ((n : ZMod (4 * M)) + (m : ZMod (4 * M)))
    have h6 := iter_int hC hω1 hω2 m (n : ZMod (4 * M))
    have h7 := hω (n : ZMod (4 * M))
    have h8 := hw 0
    have h9 : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
    have h10 := rr_ge_one ((n : ZMod (4 * M)) + (m : ZMod (4 * M)))
    have h11 : (1 : ℝ) ≤ rr ((n : ZMod (4 * M)) + (m : ZMod (4 * M))) ^ 2 := one_le_pow₀ h10
    show ‖f (n : ZMod (4 * M)) * conj (y ((n + m : ℤ) : ZMod (4 * M)))‖ ≤ _
    rw [norm_mul, RCLike.norm_conj, Int.cast_add]
    set a := ‖f (n : ZMod (4 * M))‖
    set b := ‖y ((n : ZMod (4 * M)) + (m : ZMod (4 * M)))‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have h12 : a * (ω (n : ZMod (4 * M)) * (1 + (n : ℝ) ^ 2)) ≤ K * w 0 :=
      le_trans (by gcongr) h3
    have h13 : b * w 0 ≤ K * (C ^ m.natAbs * ω (n : ZMod (4 * M))) := by
      calc b * w 0 = b * 1 * w 0 := by ring
        _ ≤ b * rr ((n : ZMod (4 * M)) + (m : ZMod (4 * M))) ^ 2 * w 0 := by gcongr
        _ ≤ K * ω ((n : ZMod (4 * M)) + (m : ZMod (4 * M))) := h4
        _ ≤ _ := by gcongr
    have h14 : (a * (ω (n : ZMod (4 * M)) * (1 + (n : ℝ) ^ 2))) * (b * w 0) ≤
        (K * w 0) * (K * (C ^ m.natAbs * ω (n : ZMod (4 * M)))) :=
      mul_le_mul h12 h13 (by positivity) (by positivity)
    rw [mul_one_div, le_div_iff₀ h9]
    have h15 : 0 < ω (n : ZMod (4 * M)) * w 0 := by positivity
    refine le_of_mul_le_mul_right ?_ h15
    calc a * b * (1 + (n : ℝ) ^ 2) * (ω (n : ZMod (4 * M)) * w 0)
        = (a * (ω (n : ZMod (4 * M)) * (1 + (n : ℝ) ^ 2))) * (b * w 0) := by ring
      _ ≤ _ := h14
      _ = _ := by ring

lemma exp_two_le_nine : Real.exp 2 ≤ 9 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

/-- The finite model with the simpler bound `R = 9`. -/
lemma finite_pair (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ) (hC : 1 ≤ C)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1))
    (K : ℝ) (hK : 0 < K) (hK2 : K ^ 2 = 11 * (9 * C) ^ 16) (M : ℕ) (hM : 2 ≤ M) :
    ∃ F Y : ℤ → ℂ, F 0 = 1 ∧ Y 0 = 1 ∧
      (∀ n : ℤ, |n| ≤ M → ‖F n‖ * w n * (1 + (n : ℝ) ^ 2) ≤ K * w 0) ∧
      (∀ n : ℤ, |n| ≤ M → ‖Y n‖ * w 0 * (1 + (n : ℝ) ^ 2) ≤ K * w n) ∧
      (∀ m : ℤ, ∑ n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M), F n * conj (Y (n + m)) = 0) ∧
      (∀ m n : ℤ, n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M) →
        ‖F n * conj (Y (n + m))‖ ≤ K ^ 2 * C ^ m.natAbs * (1 / (1 + (n : ℝ) ^ 2))) := by
  obtain ⟨F, Y, hF0, hY0, hF, hY, hsum, hbd, _⟩ :=
    finite_pair_of_ratio w hw C hC h1 h2 9 exp_two_le_nine K hK hK2 M hM
  exact ⟨F, Y, hF0, hY0, hF, hY, hsum, hbd⟩

end TI

end
end

/-! ### Part 5 -/
section
open scoped BigOperators ComplexConjugate
open Finset Filter Topology

noncomputable section

namespace TI

lemma summable_bound (c : ℝ) : Summable (fun n : ℤ => c * (1 / (1 + (n : ℝ) ^ 2))) := by
  apply Summable.mul_left
  have h1 : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_int_pow.2 one_lt_two
  have h2 : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  by_cases h : n = 0
  · subst h; norm_num
  · have h3 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    simp only [h, ite_false, add_zero]
    gcongr
    linarith

/-- Pass to the limit with a common bound `R` for the two squared radius ratios.
The real parts of the modulated finite pairs obey the same estimates. -/
theorem exists_pair_bounds_of_ratio (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ) (hC : 1 ≤ C)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1))
    (R : ℝ) (hR : Real.exp 2 ≤ R) (K : ℝ) (hK : 0 < K)
    (hK2 : K ^ 2 = 11 * (R * C) ^ 16) :
    ∃ f y : ℤ → ℂ, f 0 = 1 ∧ y 0 = 1 ∧
      (∀ n : ℤ, ‖f n‖ * w n * (1 + (n : ℝ) ^ 2) ≤ K * w 0) ∧
      (∀ n : ℤ, ‖y n‖ * w 0 * (1 + (n : ℝ) ^ 2) ≤ K * w n) ∧
      (∀ m : ℤ, HasSum (fun n : ℤ => f n * conj (y (n + m))) 0) ∧
      (∀ n, (f n).im = 0 ∧ (y n).im = 0) := by
  classical
  choose F' Y' hF0' hY0' hF' hY' hsum' hbd' hphase using fun M : ℕ =>
    finite_pair_of_ratio w hw C hC h1 h2 R hR K hK hK2 (M + 2) (by omega)
  choose a ha htwist using hphase
  -- Take real parts on the integer lifts. The phase itself need not be periodic.
  let F (M : ℕ) (n : ℤ) : ℂ := (a M ^ n * F' M n).re
  let Y (M : ℕ) (n : ℤ) : ℂ := (a M ^ n * Y' M n).re
  have hF0 (M) : F M 0 = 1 := by simp [F, hF0']
  have hY0 (M) : Y M 0 = 1 := by simp [Y, hY0']
  have hnorm (M : ℕ) (n : ℤ) (z : ℂ) : ‖((a M ^ n * z).re : ℂ)‖ ≤ ‖z‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_zpow, ha, one_zpow, one_mul]
  have hF (M : ℕ) (n : ℤ) (hn : |n| ≤ ((M + 2 : ℕ) : ℤ)) :
      ‖F M n‖ * w n * (1 + (n : ℝ) ^ 2) ≤ K * w 0 := by
    refine le_trans ?_ (hF' M n hn)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hnorm M n _) (hw n).le) (by positivity)
  have hY (M : ℕ) (n : ℤ) (hn : |n| ≤ ((M + 2 : ℕ) : ℤ)) :
      ‖Y M n‖ * w 0 * (1 + (n : ℝ) ^ 2) ≤ K * w n := by
    refine le_trans ?_ (hY' M n hn)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hnorm M n _) (hw 0).le) (by positivity)
  have hsum (M : ℕ) (m : ℤ) :
      ∑ n ∈ Finset.Ico (-(2 * ((M + 2 : ℕ) : ℤ))) (2 * ((M + 2 : ℕ) : ℤ)),
        F M n * conj (Y M (n + m)) = 0 := by
    have h := real_corr_of_phase _ (F' M) (Y' M) (a M) (ha M) m (hsum' M m) (htwist M m)
    simpa only [F, Y, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_zero] using congrArg Complex.ofReal h
  have hbd (M : ℕ) (m n : ℤ)
      (hn : n ∈ Finset.Ico (-(2 * ((M + 2 : ℕ) : ℤ))) (2 * ((M + 2 : ℕ) : ℤ))) :
      ‖F M n * conj (Y M (n + m))‖ ≤ K ^ 2 * C ^ m.natAbs * (1 / (1 + (n : ℝ) ^ 2)) := by
    refine le_trans ?_ (hbd' M m n hn)
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    exact mul_le_mul (hnorm M n _) (hnorm M (n + m) _) (norm_nonneg _) (norm_nonneg _)
  let 𝓤 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hle : (𝓤 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
  have ev : ∀ k : ℤ, ∀ᶠ M : ℕ in (𝓤 : Filter ℕ), |k| ≤ ((M + 2 : ℕ) : ℤ) := by
    intro k
    apply hle
    filter_upwards [eventually_ge_atTop k.natAbs] with M hM
    have hM' : k.natAbs ≤ M := hM
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 (by omega)
  have lim : ∀ (G : ℕ → ℂ) (R : ℝ), (∀ᶠ M in (𝓤 : Filter ℕ), ‖G M‖ ≤ R) →
      ∃ z, Tendsto G 𝓤 (𝓝 z) := by
    intro G R h
    have hc : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall _ _
    obtain ⟨z, _, hz⟩ := hc.ultrafilter_le_nhds' (𝓤.map G) (by
      rw [Ultrafilter.mem_map]
      filter_upwards [h] with M hM
      simpa using hM)
    exact ⟨z, hz⟩
  have hFb : ∀ n : ℤ, ∃ z, Tendsto (fun M => F M n) 𝓤 (𝓝 z) := by
    intro n
    refine lim _ (K * w 0 / w n) ?_
    filter_upwards [ev n] with M hM
    have h3 := hF M n (by exact_mod_cast hM)
    have h4 := hw n
    rw [le_div_iff₀ h4]
    refine le_trans ?_ h3
    have h5 : 0 ≤ ‖F M n‖ * w n := by positivity
    nlinarith [sq_nonneg (n : ℝ)]
  have hYb : ∀ n : ℤ, ∃ z, Tendsto (fun M => Y M n) 𝓤 (𝓝 z) := by
    intro n
    refine lim _ (K * w n / w 0) ?_
    filter_upwards [ev n] with M hM
    have h3 := hY M n (by exact_mod_cast hM)
    have h4 := hw 0
    rw [le_div_iff₀ h4]
    refine le_trans ?_ h3
    have h5 : 0 ≤ ‖Y M n‖ * w 0 := by positivity
    nlinarith [sq_nonneg (n : ℝ)]
  choose f hf using hFb
  choose y hy using hYb
  refine ⟨f, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : Tendsto (fun M => F M 0) 𝓤 (𝓝 1) := by
      simp only [hF0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hf 0) h3
  · have h3 : Tendsto (fun M => Y M 0) 𝓤 (𝓝 1) := by
      simp only [hY0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hy 0) h3
  · intro n
    have h3 : Tendsto (fun M => ‖F M n‖ * w n * (1 + (n : ℝ) ^ 2)) 𝓤
        (𝓝 (‖f n‖ * w n * (1 + (n : ℝ) ^ 2))) := ((hf n).norm.mul_const _).mul_const _
    refine le_of_tendsto h3 ?_
    filter_upwards [ev n] with M hM
    exact hF M n (by exact_mod_cast hM)
  · intro n
    have h3 : Tendsto (fun M => ‖Y M n‖ * w 0 * (1 + (n : ℝ) ^ 2)) 𝓤
        (𝓝 (‖y n‖ * w 0 * (1 + (n : ℝ) ^ 2))) := ((hy n).norm.mul_const _).mul_const _
    refine le_of_tendsto h3 ?_
    filter_upwards [ev n] with M hM
    exact hY M n (by exact_mod_cast hM)
  · intro m
    have hprod : ∀ n : ℤ, Tendsto (fun M => F M n * conj (Y M (n + m))) 𝓤
        (𝓝 (f n * conj (y (n + m)))) := fun n =>
      (hf n).mul ((Complex.continuous_conj.tendsto _).comp (hy (n + m)))
    have evI : ∀ n : ℤ, ∀ᶠ M : ℕ in (𝓤 : Filter ℕ),
        n ∈ Finset.Ico (-(2 * ((M + 2 : ℕ) : ℤ))) (2 * ((M + 2 : ℕ) : ℤ)) := by
      intro n
      filter_upwards [ev n] with M hM
      rw [abs_le] at hM
      rw [Finset.mem_Ico]
      constructor <;> push_cast at hM ⊢ <;> omega
    have hS := summable_bound (K ^ 2 * C ^ m.natAbs)
    have hbound : ∀ n : ℤ, ‖f n * conj (y (n + m))‖ ≤ K ^ 2 * C ^ m.natAbs * (1 / (1 + (n : ℝ) ^ 2)) := by
      intro n
      refine le_of_tendsto (hprod n).norm ?_
      filter_upwards [evI n] with M hM
      exact hbd M m n (by exact_mod_cast hM)
    have hsm : Summable (fun n : ℤ => f n * conj (y (n + m))) := Summable.of_norm_bounded hS hbound
    let T : ℕ → ℤ → ℂ := fun M n =>
      if n ∈ Finset.Ico (-(2 * ((M + 2 : ℕ) : ℤ))) (2 * ((M + 2 : ℕ) : ℤ))
        then F M n * conj (Y M (n + m)) else 0
    have hT0 : ∀ M, ∑' n, T M n = 0 := by
      intro M
      rw [tsum_eq_sum (s := Finset.Ico (-(2 * ((M + 2 : ℕ) : ℤ))) (2 * ((M + 2 : ℕ) : ℤ)))
        (fun n hn => ite_eq_right hn)]
      rw [Finset.sum_congr rfl (fun n hn => ite_eq_left hn)]
      exact hsum M m
    have hTb : ∀ᶠ M in (𝓤 : Filter ℕ), ∀ n, ‖T M n‖ ≤ K ^ 2 * C ^ m.natAbs * (1 / (1 + (n : ℝ) ^ 2)) := by
      refine Eventually.of_forall fun M n => ?_
      by_cases hn : n ∈ Finset.Ico (-(2 * ((M + 2 : ℕ) : ℤ))) (2 * ((M + 2 : ℕ) : ℤ))
      · simp only [T, ite_eq_left hn]
        exact hbd M m n (by exact_mod_cast hn)
      · simp only [T, ite_eq_right hn, norm_zero]
        have : 0 < C := by linarith
        positivity
    have hTl : ∀ n, Tendsto (fun M => T M n) 𝓤 (𝓝 (f n * conj (y (n + m)))) := by
      intro n
      refine (hprod n).congr' ?_
      filter_upwards [evI n] with M hM
      simp only [T, ite_eq_left hM]
    have hlim := tendsto_tsum_of_dominated_convergence hS hTl hTb
    simp only [hT0] at hlim
    have h0 : ∑' n, f n * conj (y (n + m)) = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [← h0]
    exact hsm.hasSum
  · intro n
    have h1 : Tendsto (fun M => (F M n).im) 𝓤 (𝓝 0) := tendsto_const_nhds
    have h2 : Tendsto (fun M => (Y M n).im) 𝓤 (𝓝 0) := tendsto_const_nhds
    exact ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hf n)) h1,
      tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hy n)) h2⟩

/-- The multiplicative-weight version with `K = √11 (9 C)^8`. The second sequence in
Theorem 1 corresponds to `n ↦ conj (y n)`. -/
theorem exists_pair_bounds (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ) (hC : 1 ≤ C)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1))
    (K : ℝ) (hK : 0 < K) (hK2 : K ^ 2 = 11 * (9 * C) ^ 16) :
    ∃ f y : ℤ → ℂ, f 0 = 1 ∧ y 0 = 1 ∧
      (∀ n : ℤ, ‖f n‖ * w n * (1 + (n : ℝ) ^ 2) ≤ K * w 0) ∧
      (∀ n : ℤ, ‖y n‖ * w 0 * (1 + (n : ℝ) ^ 2) ≤ K * w n) ∧
      (∀ m : ℤ, HasSum (fun n : ℤ => f n * conj (y (n + m))) 0) := by
  obtain ⟨f, y, hf0, hy0, hf, hy, hsum, _⟩ :=
    exists_pair_bounds_of_ratio w hw C hC h1 h2 9 exp_two_le_nine K hK hK2
  exact ⟨f, y, hf0, hy0, hf, hy, hsum⟩

/-- The complex pair with the original constant. Its entries have zero imaginary part. -/
theorem exists_pair_exact_with_reality (φ : ℤ → ℝ) (L : ℝ) (hφ : ∀ n, |φ (n + 1) - φ n| ≤ L) :
    let K := Real.sqrt 11 * Real.exp (8 * (L + 2))
    ∃ f y : ℤ → ℂ, f 0 = 1 ∧ y 0 = 1 ∧
      (∀ n : ℤ, ‖f n‖ ≤ K * Real.exp (φ 0 - φ n) / (1 + (n : ℝ) ^ 2)) ∧
      (∀ n : ℤ, ‖y n‖ ≤ K * Real.exp (φ n - φ 0) / (1 + (n : ℝ) ^ 2)) ∧
      (∀ m : ℤ, Summable (fun n : ℤ => ‖f n * y (n + m)‖) ∧
        HasSum (fun n : ℤ => f n * y (n + m)) 0) ∧
      (∀ n, (f n).im = 0 ∧ (y n).im = 0) := by
  intro K
  have hL : 0 ≤ L := (abs_nonneg _).trans (hφ 0)
  have h1 (n : ℤ) : Real.exp (φ (n + 1)) ≤ Real.exp L * Real.exp (φ n) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (hφ n)).2]
  have h2 (n : ℤ) : Real.exp (φ n) ≤ Real.exp L * Real.exp (φ (n + 1)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (hφ n)).1]
  have hK2 : K ^ 2 = 11 * (Real.exp 2 * Real.exp L) ^ 16 := by
    dsimp only [K]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11), Real.exp_ofNat_mul,
      Real.exp_add, mul_comm (Real.exp L), ← pow_mul]
  obtain ⟨f, z, hf0, hz0, hf, hz, hsum, hreal⟩ := exists_pair_bounds_of_ratio
    (fun n => Real.exp (φ n)) (fun n => Real.exp_pos _) (Real.exp L)
    (Real.one_le_exp_iff.mpr hL) h1 h2 (Real.exp 2) le_rfl K (by dsimp only [K]; positivity) hK2
  refine ⟨f, fun n => conj (z n), hf0, by simp [hz0], ?_, ?_, ?_, ?_⟩
  · intro n
    rw [le_div_iff₀ (by positivity), Real.exp_sub, ← mul_div_assoc,
      le_div_iff₀ (Real.exp_pos _), mul_right_comm]
    exact hf n
  · intro n
    rw [RCLike.norm_conj, le_div_iff₀ (by positivity), Real.exp_sub, ← mul_div_assoc,
      le_div_iff₀ (Real.exp_pos _), mul_right_comm]
    exact hz n
  · exact fun m => ⟨(hsum m).summable.norm, hsum m⟩
  · exact fun n => ⟨(hreal n).1, by simp [(hreal n).2]⟩

/-- **Theorem 1.** For a real function on the integers with increments bounded in absolute
value by `L`, the pair has the stated constant `√11 exp (8 (L + 2))`. The second sequence is
already conjugated, so its translates pair bilinearly with the first sequence. -/
theorem exists_pair_exact (φ : ℤ → ℝ) (L : ℝ) (hφ : ∀ n, |φ (n + 1) - φ n| ≤ L) :
    let K := Real.sqrt 11 * Real.exp (8 * (L + 2))
    ∃ f y : ℤ → ℂ, f 0 = 1 ∧ y 0 = 1 ∧
      (∀ n : ℤ, ‖f n‖ ≤ K * Real.exp (φ 0 - φ n) / (1 + (n : ℝ) ^ 2)) ∧
      (∀ n : ℤ, ‖y n‖ ≤ K * Real.exp (φ n - φ 0) / (1 + (n : ℝ) ^ 2)) ∧
      (∀ m : ℤ, Summable (fun n : ℤ => ‖f n * y (n + m)‖) ∧
        HasSum (fun n : ℤ => f n * y (n + m)) 0) := by
  obtain ⟨f, y, hf0, hy0, hf, hy, hsum, _⟩ := exists_pair_exact_with_reality φ L hφ
  exact ⟨f, y, hf0, hy0, hf, hy, hsum⟩

/-- **Remark 10.** The same normalization, bounds and absolutely convergent vanishing
cross-correlations hold for a pair of real sequences, with no change in the constant. -/
theorem exists_real_pair_exact (φ : ℤ → ℝ) (L : ℝ) (hφ : ∀ n, |φ (n + 1) - φ n| ≤ L) :
    let K := Real.sqrt 11 * Real.exp (8 * (L + 2))
    ∃ f y : ℤ → ℝ, f 0 = 1 ∧ y 0 = 1 ∧
      (∀ n : ℤ, |f n| ≤ K * Real.exp (φ 0 - φ n) / (1 + (n : ℝ) ^ 2)) ∧
      (∀ n : ℤ, |y n| ≤ K * Real.exp (φ n - φ 0) / (1 + (n : ℝ) ^ 2)) ∧
      (∀ m : ℤ, Summable (fun n : ℤ => |f n * y (n + m)|) ∧
        HasSum (fun n : ℤ => f n * y (n + m)) 0) := by
  intro K
  obtain ⟨f, y, hf0, hy0, hf, hy, hsum, hreal⟩ := exists_pair_exact_with_reality φ L hφ
  refine ⟨fun n => (f n).re, fun n => (y n).re, by simp [hf0], by simp [hy0],
    fun n => (Complex.abs_re_le_norm _).trans (hf n),
    fun n => (Complex.abs_re_le_norm _).trans (hy n), ?_⟩
  intro m
  have h : HasSum (fun n : ℤ => (f n).re * (y (n + m)).re) 0 := by
    simpa only [Complex.mul_re, fun n => (hreal n).1, zero_mul, sub_zero, Complex.zero_re]
      using Complex.hasSum_re (hsum m).2
  exact ⟨h.summable.abs, h⟩

/-- **Theorem 1**, qualitative form: for every positive weight on `ℤ` whose consecutive
ratios are bounded there are nonzero `f`, `y` with `∑ |f| w < ∞`, `∑ |y| / w < ∞` and
`∑ₙ f n * y (n + m) = 0` for all `m`. -/
theorem exists_pair (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ f y : ℤ → ℂ, f ≠ 0 ∧ y ≠ 0 ∧ Summable (fun n => ‖f n‖ * w n) ∧
      Summable (fun n => ‖y n‖ / w n) ∧ ∀ m : ℤ, HasSum (fun n : ℤ => f n * y (n + m)) 0 := by
  have hC' : C ≤ max C 1 := le_max_left _ _
  have h1' : ∀ n, w (n + 1) ≤ max C 1 * w n := fun n =>
    (h1 n).trans (mul_le_mul_of_nonneg_right hC' (hw _).le)
  have h2' : ∀ n, w n ≤ max C 1 * w (n + 1) := fun n =>
    (h2 n).trans (mul_le_mul_of_nonneg_right hC' (hw _).le)
  have hpos : (0 : ℝ) < 11 * (9 * max C 1) ^ 16 := by
    have : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  obtain ⟨f, y, hf0, hy0, hf, hy, h⟩ := exists_pair_bounds w hw (max C 1) (le_max_right _ _) h1' h2'
    (Real.sqrt (11 * (9 * max C 1) ^ 16)) (Real.sqrt_pos.2 hpos) (Real.sq_sqrt hpos.le)
  set K := Real.sqrt (11 * (9 * max C 1) ^ 16)
  refine ⟨f, fun n => conj (y n), ?_, ?_, ?_, ?_, h⟩
  · intro h; rw [h] at hf0; simp at hf0
  · intro h
    have := congrFun h 0
    simp [hy0] at this
  · refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (hw n).le) (fun n => ?_)
      (summable_bound (K * w 0))
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact hf n
  · refine Summable.of_nonneg_of_le (fun n => div_nonneg (norm_nonneg _) (hw n).le) (fun n => ?_)
      (summable_bound (K * (w 0)⁻¹))
    have h3 := hy n
    have h4 := hw n
    have h5 := hw 0
    rw [RCLike.norm_conj, mul_one_div, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ h4, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ h5]
    linarith

end TI

end
end

/-! ### Part 6 -/
section
open scoped BigOperators ComplexConjugate ENNReal
open Finset Filter Topology

noncomputable section

namespace TI

/-- `ℓ^p(ℤ)` with complex values -/
abbrev Lp (p : ℝ≥0∞) := lp (fun _ : ℤ => ℂ) p

section pairing
variable {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

lemma p_ne_zero : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1.out).ne'

lemma pair_summable (Y : ℤ → ℂ) (hY : Summable (fun n => ‖Y n‖)) (x : Lp p) :
    Summable (fun n => x n * Y n) := by
  refine Summable.of_norm_bounded (hY.mul_left ‖x‖) fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm p_ne_zero x n) (norm_nonneg _)

/-- the continuous functional `x ↦ ∑ₙ x n * Y n` for `Y ∈ ℓ¹` -/
def pairing (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (Y : ℤ → ℂ) (hY : Summable (fun n => ‖Y n‖)) :
    Lp p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n, x n * Y n
      map_add' := by
        intro a b
        rw [← (pair_summable Y hY a).tsum_add (pair_summable Y hY b)]
        refine tsum_congr fun n => ?_
        rw [FunLike.coe_add, Pi.add_apply, add_mul]
      map_smul' := by
        intro c a
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    (∑' n, ‖Y n‖) (by
      intro x
      have h1 : ∀ n, ‖x n * Y n‖ ≤ ‖x‖ * ‖Y n‖ := fun n => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm p_ne_zero x n) (norm_nonneg _)
      have h2 : Summable (fun n => ‖x n * Y n‖) :=
        Summable.of_nonneg_of_le (fun n => norm_nonneg _) h1 (hY.mul_left ‖x‖)
      calc ‖∑' n, x n * Y n‖ ≤ ∑' n, ‖x n * Y n‖ := norm_tsum_le_tsum_norm h2
        _ ≤ ∑' n, ‖x‖ * ‖Y n‖ := h2.tsum_le_tsum h1 (hY.mul_left ‖x‖)
        _ = (∑' n, ‖Y n‖) * ‖x‖ := by rw [tsum_mul_left, mul_comm])

lemma pairing_apply (Y : ℤ → ℂ) (hY : Summable (fun n => ‖Y n‖)) (x : Lp p) :
    pairing p Y hY x = ∑' n, x n * Y n := rfl

lemma pairing_single (Y : ℤ → ℂ) (hY : Summable (fun n => ‖Y n‖)) (i : ℤ) (c : ℂ) :
    pairing p Y hY (lp.single p i c) = c * Y i := by
  rw [pairing_apply, tsum_eq_single i]
  · rw [lp.single_apply_self]
  · intro n hn
    rw [lp.single_apply_ne _ _ _ hn, zero_mul]

/-- an absolutely summable sequence as an element of `ℓ^p` -/
def ofSummable (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)] (F : ℤ → ℂ) (hF : Summable (fun n => ‖F n‖)) :
    Lp p :=
  ⟨F, by
    have h1 : Memℓp (E := fun _ : ℤ => ℂ) F 1 := memℓp_gen (by simpa using hF)
    exact h1.of_exponent_ge hp1.out⟩

lemma ofSummable_apply (F : ℤ → ℂ) (hF : Summable (fun n => ‖F n‖)) (n : ℤ) :
    ofSummable p F hF n = F n := rfl

end pairing

lemma ratio_nat {w : ℤ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) (k : ℕ) :
    ∀ n : ℤ, w (n + k) ≤ C ^ k * w n ∧ w n ≤ C ^ k * w (n + k) := by
  have hC0 : 0 ≤ C := by linarith
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    have e1 : n + ((k + 1 : ℕ) : ℤ) = n + k + 1 := by push_cast; ring
    rw [e1]
    constructor
    · calc w (n + k + 1) ≤ C * w (n + k) := h1 _
        _ ≤ C * (C ^ k * w n) := mul_le_mul_of_nonneg_left (ih n).1 hC0
        _ = C ^ (k + 1) * w n := by ring
    · calc w n ≤ C ^ k * w (n + k) := (ih n).2
        _ ≤ C ^ k * (C * w (n + k + 1)) := mul_le_mul_of_nonneg_left (h2 _) (by positivity)
        _ = _ := by ring

lemma ratio_int {w : ℤ → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) (m n : ℤ) :
    w (n + m) ≤ C ^ m.natAbs * w n := by
  rcases le_or_gt 0 m with h | h
  · have := (ratio_nat hC h1 h2 m.natAbs n).1
    rwa [show n + (m.natAbs : ℤ) = n + m by omega] at this
  · have := (ratio_nat hC h1 h2 m.natAbs (n + m)).2
    rwa [show n + m + (m.natAbs : ℤ) = n by omega] at this

/-- **Corollary 2.**  `x ∈ ℓ^p(ℤ)` stands for the element `a n = x n / w n` of the weighted space
`ℓ^p(ℤ, w)` (so `‖a‖_{p,w} = ‖x‖_p`).  There is a closed subspace, neither `0` nor everything,
which contains with `a` every translate `n ↦ a (n - k)`, `k ∈ ℤ`. -/
theorem exists_translation_invariant_subspace (p : ℝ≥0∞) [hp1 : Fact (1 ≤ p)]
    (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (C : ℝ)
    (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1)) :
    ∃ M : Submodule ℂ (Lp p), IsClosed (M : Set (Lp p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, ∀ k : ℤ, ∀ x' : Lp p,
        (∀ n, x' n / (w n : ℂ) = x (n - k) / (w (n - k) : ℂ)) → x' ∈ M := by
  classical
  have hC' : C ≤ max C 1 := le_max_left _ _
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  have h1' : ∀ n, w (n + 1) ≤ max C 1 * w n := fun n =>
    (h1 n).trans (mul_le_mul_of_nonneg_right hC' (hw _).le)
  have h2' : ∀ n, w n ≤ max C 1 * w (n + 1) := fun n =>
    (h2 n).trans (mul_le_mul_of_nonneg_right hC' (hw _).le)
  have hwc : ∀ n, (w n : ℂ) ≠ 0 := fun n => by exact_mod_cast (hw n).ne'
  obtain ⟨f, y, hf0, hy0, hf, hy, h⟩ := exists_pair w hw C h1 h2
  -- the functionals
  have hYs : ∀ m : ℤ, Summable (fun n : ℤ => ‖y (n + m) / (w n : ℂ)‖) := by
    intro m
    have h3 : Summable (fun n : ℤ => max C 1 ^ m.natAbs * (‖y (n + m)‖ / w (n + m))) :=
      (((Equiv.addRight m).summable_iff (f := fun n : ℤ => ‖y n‖ / w n)).2 hy).mul_left _
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) h3
    have h4 := ratio_int hC1 h1' h2' m n
    have h5 := hw n
    have h6 := hw (n + m)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h5, div_le_iff₀ h5]
    calc ‖y (n + m)‖ = ‖y (n + m)‖ / w (n + m) * w (n + m) := by field_simp
      _ ≤ ‖y (n + m)‖ / w (n + m) * (max C 1 ^ m.natAbs * w n) := by gcongr
      _ = _ := by ring
  let ℓ : ℤ → (Lp p →L[ℂ] ℂ) := fun m => pairing p (fun n => y (n + m) / (w n : ℂ)) (hYs m)
  have hℓ : ∀ m x, ℓ m x = ∑' n, x n / (w n : ℂ) * y (n + m) := by
    intro m x
    simp only [ℓ, pairing_apply]
    refine tsum_congr fun n => ?_
    ring
  let M : Submodule ℂ (Lp p) := ⨅ m, LinearMap.ker (ℓ m : Lp p →ₗ[ℂ] ℂ)
  have hM : ∀ x, x ∈ M ↔ ∀ m, ℓ m x = 0 := by
    intro x
    simp only [M, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · have h3 : (M : Set (Lp p)) = ⋂ m, (ℓ m) ⁻¹' {0} := by
      ext x
      simp only [SetLike.mem_coe, hM, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rw [h3]
    exact isClosed_iInter fun m => isClosed_singleton.preimage (ℓ m).continuous
  · -- `f` gives a nonzero element
    obtain ⟨n0, hn0⟩ : ∃ n, f n ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf0 (funext hc)
    have hFs : Summable (fun n : ℤ => ‖f n * (w n : ℂ)‖) := by
      refine hf.congr fun n => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw n)]
    intro hbot
    have h3 : ofSummable p _ hFs ∈ M := by
      rw [hM]
      intro m
      rw [hℓ, ← (h m).tsum_eq]
      refine tsum_congr fun n => ?_
      rw [ofSummable_apply, mul_div_assoc, div_self (hwc n), mul_one]
    rw [hbot, Submodule.mem_bot] at h3
    have h4 : ofSummable p _ hFs n0 = 0 := by rw [h3]; rfl
    rw [ofSummable_apply] at h4
    exact (mul_ne_zero hn0 (hwc n0)) h4
  · obtain ⟨n0, hn0⟩ : ∃ n, y n ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hy0 (funext hc)
    intro htop
    have h3 : (lp.single p n0 (1 : ℂ) : Lp p) ∈ M := by rw [htop]; exact Submodule.mem_top
    have h4 := (hM _).1 h3 0
    simp only [ℓ, pairing_single, add_zero, one_mul] at h4
    exact (div_ne_zero hn0 (hwc n0)) h4
  · intro x hx k x' hx'
    rw [hM] at hx ⊢
    intro m
    have h3 := hx (m + k)
    rw [hℓ] at h3 ⊢
    rw [← h3, ← (Equiv.subRight k).tsum_eq (fun n => x n / (w n : ℂ) * y (n + (m + k)))]
    refine tsum_congr fun n => ?_
    rw [hx', Equiv.subRight_apply]
    congr 2
    ring

end TI

end
end

/-! ### Part 7 -/
section
open scoped BigOperators ComplexConjugate ENNReal
open Finset Filter Topology

noncomputable section

namespace TI

lemma Scalar.exists_u {𝕜 : Type*} [Field 𝕜] (a : ℤ → 𝕜) (ha : ∀ n, a n ≠ 0) :
    ∃ u : ℤ → 𝕜, (∀ n, u n ≠ 0) ∧ ∀ n, u (n + 1) = a n * u n := by
  classical
  let u : ℤ → 𝕜 := fun n =>
    if 0 ≤ n then ∏ i ∈ range n.toNat, a (i : ℤ)
      else ∏ i ∈ range (-n).toNat, (a (-((i : ℤ) + 1)))⁻¹
  refine ⟨u, ?_, ?_⟩
  · intro n
    simp only [u]
    split_ifs
    · exact Finset.prod_ne_zero_iff.2 fun i _ => ha _
    · exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (ha _)
  · intro n
    rcases le_or_gt 0 n with h | h
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have e1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
      have h0 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
      simp only [u, h, h0, ite_true, e1, Int.toNat_natCast, Finset.prod_range_succ]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      have h1 : ¬ (0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
      have e2 : (- -((k : ℤ) + 1)).toNat = k + 1 := by omega
      have e3 : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
      rw [e3]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp only [u, h1, ite_false, e2]
        simp [ha]
      · have h2 : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
        have e4 : (- -(k : ℤ)).toNat = k := by omega
        simp only [u, h1, h2, ite_false, e2, e4, Finset.prod_range_succ]
        have := ha (-((k : ℤ) + 1))
        field_simp

lemma exists_u (a : ℤ → ℂ) (ha : ∀ n, a n ≠ 0) :
    ∃ u : ℤ → ℂ, (∀ n, u n ≠ 0) ∧ ∀ n, u (n + 1) = a n * u n :=
  Scalar.exists_u a ha

lemma Scalar.diag_const {𝕜 : Type*} (β : ℤ → ℤ → 𝕜) (h : ∀ n j, β (n + 1) (j + 1) = β n j) (k j : ℤ) :
    β (j + k) j = β k 0 := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [← ih, ← h (i + k) i]; congr 1; ring
  | pred i ih => rw [← ih, ← h (-(i : ℤ) - 1 + k) (-(i : ℤ) - 1)]; congr 1 <;> ring

lemma diag_const (β : ℤ → ℤ → ℂ) (h : ∀ n j, β (n + 1) (j + 1) = β n j) (k j : ℤ) :
    β (j + k) j = β k 0 :=
  Scalar.diag_const β h k j

section shift
variable {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

/-- matrix entries -/
def ent (B : Lp p →L[ℂ] Lp p) (n j : ℤ) : ℂ := B (lp.single p j (1 : ℂ)) n

lemma ent_le (B : Lp p →L[ℂ] Lp p) (n j : ℤ) : ‖ent B n j‖ ≤ ‖B‖ := by
  unfold ent
  refine (lp.norm_apply_le_norm p_ne_zero _ n).trans ?_
  refine (B.le_opNorm _).trans ?_
  rw [lp.norm_single (lt_of_lt_of_le zero_lt_one hp1.out)]
  simp

lemma T_single (a : ℤ → ℂ) (T : Lp p →L[ℂ] Lp p) (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n)
    (j : ℤ) : T (lp.single p j (1 : ℂ)) = a j • lp.single p (j + 1) (1 : ℂ) := by
  classical
  apply lp.ext
  funext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  rw [hT, FunLike.coe_smul, Pi.smul_apply, lp.single_apply, lp.single_apply, smul_eq_mul]
  by_cases h : m = j
  · subst h; simp
  · have h' : m + 1 ≠ j + 1 := by omega
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']; simp

lemma ent_comm (a : ℤ → ℂ) (T B : Lp p →L[ℂ] Lp p)
    (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n) (hB : B ∘L T = T ∘L B) (n j : ℤ) :
    a j * ent B (n + 1) (j + 1) = a n * ent B n j := by
  have h1 : B (T (lp.single p j (1 : ℂ))) = T (B (lp.single p j (1 : ℂ))) := by
    have := congrArg (fun S : Lp p →L[ℂ] Lp p => S (lp.single p j (1 : ℂ))) hB
    simpa using this
  have h2 := congrArg (fun z : Lp p => z (n + 1)) h1
  simp only [T_single a T hT, map_smul, hT] at h2
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
  exact h2

lemma apply_hasSum (hp : p ≠ ⊤) (B : Lp p →L[ℂ] Lp p) (x : Lp p) (n : ℤ) :
    HasSum (fun j => x j * ent B n j) (B x n) := by
  have h1 := lp.hasSum_single hp x
  have h2 := ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) p n).comp B).hasSum h1
  have h3 : ∀ j, ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) p n).comp B) (lp.single p j (x j)) =
      x j * ent B n j := by
    intro j
    have h4 : (lp.single p j (x j) : Lp p) = x j • lp.single p j (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [h4, map_smul, smul_eq_mul]
    rfl
  simp only [h3] at h2
  exact h2

/-- **Bilateral weighted shifts on `ℓ^p(ℤ)`** (Shields' Question 23 for `p = 2`).  Let `T` be a bilateral weighted shift on
`ℓ^p(ℤ)`, `1 ≤ p < ∞`, i.e. a bounded operator with `(T x) (n+1) = a n * x n`, and `T ≠ 0`.
Then `T` has a closed subspace, neither `0` nor everything, which is invariant under every bounded
operator commuting with `T`. -/
theorem weighted_shift_hyperinvariant (hp : p ≠ ⊤) (a : ℤ → ℂ) (T : Lp p →L[ℂ] Lp p)
    (hT : ∀ (x : Lp p) (n : ℤ), T x (n + 1) = a n * x n) (hT0 : T ≠ 0) :
    ∃ M : Submodule ℂ (Lp p), IsClosed (M : Set (Lp p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : Lp p →L[ℂ] Lp p, B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  classical
  have hsingle : ∀ j : ℤ, (lp.single p j (1 : ℂ) : Lp p) ≠ 0 := by
    intro j h
    have := congrArg (fun z : Lp p => z j) h
    simp at this
  have haT : ∀ n, ‖a n‖ ≤ ‖T‖ := by
    intro n
    have h1 := ent_le T (n + 1) n
    unfold ent at h1
    rwa [hT, lp.single_apply_self, mul_one] at h1
  by_cases hz : ∃ n, a n = 0
  · -- a zero weight: the kernel of `T`
    obtain ⟨n0, hn0⟩ := hz
    refine ⟨LinearMap.ker (T : Lp p →ₗ[ℂ] Lp p), T.isClosed_ker, ?_, ?_, ?_⟩
    · intro h
      have h1 : (lp.single p n0 (1 : ℂ) : Lp p) ∈ LinearMap.ker (T : Lp p →ₗ[ℂ] Lp p) := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, T_single a T hT, hn0, zero_smul]
      rw [h, Submodule.mem_bot] at h1
      exact hsingle _ h1
    · intro h
      apply hT0
      ext1 x
      have h1 : x ∈ LinearMap.ker (T : Lp p →ₗ[ℂ] Lp p) := by rw [h]; exact Submodule.mem_top
      simpa using h1
    · intro B hB x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
      have h1 := congrArg (fun S : Lp p →L[ℂ] Lp p => S x) hB
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [← h1, hx, map_zero]
  push Not at hz
  obtain ⟨u, hu0, hu⟩ := exists_u a hz
  -- the normalised matrix is constant on diagonals
  have hβ : ∀ B : Lp p →L[ℂ] Lp p, B ∘L T = T ∘L B → ∀ k j : ℤ,
      ent B (j + k) j * u j / u (j + k) = ent B k 0 * u 0 / u k := by
    intro B hB k j
    refine diag_const (fun n j => ent B n j * u j / u n) ?_ k j
    intro n j
    have h1 := ent_comm a T B hT hB n j
    have h2 := hu0 n
    have h3 := hz n
    simp only [hu]
    rw [div_eq_div_iff (mul_ne_zero h3 h2) h2]
    calc ent B (n + 1) (j + 1) * (a j * u j) * u n
        = (a j * ent B (n + 1) (j + 1)) * u j * u n := by ring
      _ = (a n * ent B n j) * u j * u n := by rw [h1]
      _ = _ := by ring
  by_cases hinf : ∀ ε : ℝ, 0 < ε → ∃ n, ‖a n‖ < ε
  · -- weights not bounded below: the commutant is lower triangular
    have htri : ∀ B : Lp p →L[ℂ] Lp p, B ∘L T = T ∘L B → ∀ n j : ℤ, n < j → ent B n j = 0 := by
      intro B hB n j hnj
      obtain ⟨k, hk⟩ : ∃ k : ℕ, j = n + (k + 1) := ⟨(j - n - 1).toNat, by omega⟩
      let A : ℝ := max ‖T‖ 1
      have hA1 : 1 ≤ A := le_max_right _ _
      have hgrow : ∀ (l : ℕ) (i : ℤ), ‖u (i + l)‖ ≤ A ^ l * ‖u i‖ := by
        intro l
        induction l with
        | zero => intro i; simp
        | succ l ih =>
          intro i
          have e1 : i + ((l + 1 : ℕ) : ℤ) = i + l + 1 := by push_cast; ring
          rw [e1, hu, norm_mul]
          calc ‖a (i + l)‖ * ‖u (i + l)‖ ≤ A * (A ^ l * ‖u i‖) :=
                mul_le_mul ((haT _).trans (le_max_left _ _)) (ih i) (norm_nonneg _) (by positivity)
            _ = _ := by ring
      -- the constant on the diagonal
      obtain ⟨c, hc⟩ : ∃ c, c = ent B (-((k : ℤ) + 1)) 0 * u 0 / u (-((k : ℤ) + 1)) := ⟨_, rfl⟩
      have hci : ∀ i : ℤ, ‖c‖ ≤ ‖B‖ * A ^ k * ‖a (i + k)‖ := by
        intro i
        have h1 := hβ B hB (-((k : ℤ) + 1)) (i + k + 1)
        rw [← hc] at h1
        have e2 : i + (k : ℤ) + 1 + -((k : ℤ) + 1) = i := by ring
        rw [e2, hu] at h1
        have h3 : 0 < ‖u i‖ := norm_pos_iff.2 (hu0 i)
        rw [← h1, norm_div, norm_mul, norm_mul, div_le_iff₀ h3]
        calc ‖ent B i (i + k + 1)‖ * (‖a (i + k)‖ * ‖u (i + k)‖)
            ≤ ‖B‖ * (‖a (i + k)‖ * (A ^ k * ‖u i‖)) := by
              refine mul_le_mul (ent_le B _ _) ?_ (by positivity) (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left (hgrow k i) (norm_nonneg _)
          _ = _ := by ring
      have hc0 : c = 0 := by
        by_contra hne
        have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hne
        have hD : 0 < ‖B‖ * A ^ k + 1 := by positivity
        obtain ⟨n', hn'⟩ := hinf (‖c‖ / (‖B‖ * A ^ k + 1)) (by positivity)
        have h1 := hci (n' - k)
        rw [sub_add_cancel] at h1
        rw [lt_div_iff₀ hD] at hn'
        have h2 : 0 ≤ ‖a n'‖ := norm_nonneg _
        nlinarith
      have h1 := hβ B hB (-((k : ℤ) + 1)) j
      rw [← hc, hc0] at h1
      have e3 : j + -((k : ℤ) + 1) = n := by omega
      rw [e3, div_eq_zero_iff, mul_eq_zero] at h1
      rcases h1 with (h1 | h1) | h1
      · exact h1
      · exact absurd h1 (hu0 j)
      · exact absurd h1 (hu0 n)
    let M : Submodule ℂ (Lp p) :=
      ⨅ n : {n : ℤ // n < 0}, LinearMap.ker (lp.evalCLM ℂ (fun _ : ℤ => ℂ) p n.1 : Lp p →ₗ[ℂ] ℂ)
    have hM : ∀ x, x ∈ M ↔ ∀ n : ℤ, n < 0 → x n = 0 := by
      intro x
      simp only [M, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
      rfl
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · have h3 : (M : Set (Lp p)) =
          ⋂ n : {n : ℤ // n < 0}, (lp.evalCLM ℂ (fun _ : ℤ => ℂ) p n.1) ⁻¹' {0} := by
        ext x
        simp only [SetLike.mem_coe, hM, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
          Subtype.forall]
        rfl
      rw [h3]
      exact isClosed_iInter fun n => isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
    · intro h
      have h1 : (lp.single p (0 : ℤ) (1 : ℂ) : Lp p) ∈ M := by
        rw [hM]
        intro n hn
        exact lp.single_apply_ne _ _ _ hn.ne
      rw [h, Submodule.mem_bot] at h1
      exact hsingle _ h1
    · intro h
      have h1 : (lp.single p (-1 : ℤ) (1 : ℂ) : Lp p) ∈ M := by rw [h]; exact Submodule.mem_top
      have h2 := (hM _).1 h1 (-1) (by norm_num)
      rw [lp.single_apply_self] at h2
      exact one_ne_zero h2
    · intro B hB x hx
      rw [hM] at hx ⊢
      intro n hn
      have h1 := apply_hasSum hp B x n
      have h2 : (fun j => x j * ent B n j) = fun _ => 0 := by
        funext j
        rcases lt_or_ge j 0 with hj | hj
        · rw [hx j hj, zero_mul]
        · rw [htri B hB n j (lt_of_lt_of_le hn hj), mul_zero]
      rw [h2] at h1
      exact h1.unique hasSum_zero
  · -- weights bounded below: apply the theorem
    push Not at hinf
    obtain ⟨ε, hε, ha⟩ := hinf
    let C : ℝ := max ‖T‖ ε⁻¹
    obtain ⟨f, y, hf0, hy0, hf, hy, h⟩ := exists_pair (fun n => ‖u n‖)
      (fun n => norm_pos_iff.2 (hu0 n)) C
      (fun n => by
        rw [hu, norm_mul]
        exact mul_le_mul_of_nonneg_right ((haT n).trans (le_max_left _ _)) (norm_nonneg _))
      (fun n => by
        rw [hu, norm_mul]
        have h1 : 1 ≤ C * ‖a n‖ := by
          calc (1 : ℝ) = ε⁻¹ * ε := by field_simp
            _ ≤ C * ‖a n‖ := mul_le_mul (le_max_right _ _) (ha n) hε.le
                ((inv_pos.2 hε).le.trans (le_max_right _ _))
        calc ‖u n‖ = 1 * ‖u n‖ := by ring
          _ ≤ (C * ‖a n‖) * ‖u n‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = _ := by ring)
    have hFs : Summable (fun n : ℤ => ‖f n * u n‖) := hf.congr fun n => (norm_mul _ _).symm
    have hYs : Summable (fun n : ℤ => ‖y n / u n‖) := hy.congr fun n => (norm_div _ _).symm
    let ℓ := pairing p (fun n => y n / u n) hYs
    let M : Submodule ℂ (Lp p) :=
      ⨅ B : {B : Lp p →L[ℂ] Lp p // B ∘L T = T ∘L B}, LinearMap.ker (ℓ.comp B.1 : Lp p →ₗ[ℂ] ℂ)
    have hM : ∀ x, x ∈ M ↔ ∀ B : Lp p →L[ℂ] Lp p, B ∘L T = T ∘L B → ℓ (B x) = 0 := by
      intro x
      simp only [M, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
      rfl
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · have h3 : (M : Set (Lp p)) =
          ⋂ B : {B : Lp p →L[ℂ] Lp p // B ∘L T = T ∘L B}, (ℓ.comp B.1) ⁻¹' {0} := by
        ext x
        simp only [SetLike.mem_coe, hM, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
          Subtype.forall]
        rfl
      rw [h3]
      exact isClosed_iInter fun B => isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
    · obtain ⟨n0, hn0⟩ : ∃ n, f n ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hf0 (funext hc)
      intro hbot
      have h3 : ofSummable p _ hFs ∈ M := by
        rw [hM]
        intro B hB
        simp only [ℓ, pairing_apply]
        -- double series
        let G : ℤ × ℤ → ℂ := fun q => (f q.2 * u q.2) * ent B q.1 q.2 * (y q.1 / u q.1)
        have hG : Summable G := by
          have h4 : Summable (fun q : ℤ × ℤ => ‖B‖ * (‖y q.1 / u q.1‖ * ‖f q.2 * u q.2‖)) :=
            (hYs.mul_of_nonneg hFs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left _
          refine Summable.of_norm_bounded h4 fun q => ?_
          simp only [G]
          rw [norm_mul, norm_mul]
          calc ‖f q.2 * u q.2‖ * ‖ent B q.1 q.2‖ * ‖y q.1 / u q.1‖
              ≤ ‖f q.2 * u q.2‖ * ‖B‖ * ‖y q.1 / u q.1‖ := by
                gcongr; exact ent_le B _ _
            _ = _ := by ring
        have h5 : ∑' n, (B (ofSummable p _ hFs)) n * (y n / u n) = ∑' q, G q := by
          rw [hG.tsum_prod]
          refine tsum_congr fun n => ?_
          rw [← (apply_hasSum hp B (ofSummable p _ hFs) n).tsum_eq, ← tsum_mul_right]
          rfl
        rw [h5]
        -- sum along diagonals
        let E : ℤ × ℤ ≃ ℤ × ℤ :=
          { toFun := fun q => (q.2 + q.1, q.2)
            invFun := fun q => (q.1 - q.2, q.2)
            left_inv := by intro q; ext <;> simp
            right_inv := by intro q; ext <;> simp }
        have hE : Summable (fun q => G (E q)) := (E.summable_iff).2 hG
        rw [← E.tsum_eq G, hE.tsum_prod]
        have h6 : ∀ k : ℤ, ∑' j, G (E (k, j)) = 0 := by
          intro k
          have h7 : ∀ j, G (E (k, j)) = (ent B k 0 * u 0 / u k) * (f j * y (j + k)) := by
            intro j
            rw [← hβ B hB k j]
            simp only [G, E, Equiv.coe_fn_mk]
            have h8 := hu0 j
            have h9 := hu0 (j + k)
            field_simp
          rw [tsum_congr h7, tsum_mul_left, (h k).tsum_eq, mul_zero]
        rw [tsum_congr h6, tsum_zero]
      rw [hbot, Submodule.mem_bot] at h3
      have h4 : ofSummable p _ hFs n0 = 0 := by rw [h3]; rfl
      rw [ofSummable_apply] at h4
      exact (mul_ne_zero hn0 (hu0 n0)) h4
    · obtain ⟨n0, hn0⟩ : ∃ n, y n ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hy0 (funext hc)
      intro htop
      have h3 : (lp.single p n0 (1 : ℂ) : Lp p) ∈ M := by rw [htop]; exact Submodule.mem_top
      have h4 := (hM _).1 h3 (ContinuousLinearMap.id ℂ _) (by ext x; rfl)
      simp only [ℓ, ContinuousLinearMap.id_apply, pairing_single, one_mul] at h4
      exact (div_ne_zero hn0 (hu0 n0)) h4
    · intro B hB x hx
      rw [hM] at hx ⊢
      intro B' hB'
      have h1 : (B' ∘L B) ∘L T = T ∘L (B' ∘L B) := by
        rw [ContinuousLinearMap.comp_assoc, hB, ← ContinuousLinearMap.comp_assoc, hB',
          ContinuousLinearMap.comp_assoc]
      have h2 := hx (B' ∘L B) h1
      rwa [ContinuousLinearMap.comp_apply] at h2

end shift

/-- the Hilbert space case `p = 2` of the previous theorem -/
theorem shields_question_23 (a : ℤ → ℂ) (T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2)
    (hT : ∀ (x : lp (fun _ : ℤ => ℂ) 2) (n : ℤ), T x (n + 1) = a n * x n) (hT0 : T ≠ 0) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => ℂ) 2),
      IsClosed (M : Set (lp (fun _ : ℤ => ℂ) 2)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M :=
  weighted_shift_hyperinvariant ENNReal.ofNat_ne_top a T hT hT0

end TI

end
end

#print axioms TI.exists_pair_bounds
#print axioms TI.exists_pair
#print axioms TI.exists_translation_invariant_subspace
#print axioms TI.weighted_shift_hyperinvariant
#print axioms TI.shields_question_23
