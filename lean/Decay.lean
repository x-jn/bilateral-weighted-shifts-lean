module

public import TranslationInvariant

@[expose] public section

/-!
# Polynomial decay of arbitrary order

Remark 9 follows by testing a degree-`k` multiplier on `k+1` adjacent points.
The finite pairs have uniformly bounded weighted square sums. These imply
a uniform bound on the absolute tails of each shifted correlation.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
open Finset Filter Topology Polynomial

namespace TI

section cycle
variable {N : ℕ} [NeZero N]

/-- Normalize a polynomial witnessing failure of smallness at the origin. -/
lemma normalized_polynomial (d : ℕ) (W : ZMod N → ℝ) (hW : W 0 = 1)
    (K : ℝ) (hK : 0 < K) (hs : ¬ Small d W (1 / K ^ 2)) :
    ∃ P : ℂ[X], P.degree < d ∧ P.eval (e (0 : ZMod N)) = 1 ∧
      (∑ x, (‖P.eval (e x)‖ * W x) ^ 2) ≤ K ^ 2 := by
  unfold Small at hs
  push Not at hs
  obtain ⟨P, hd, h⟩ := hs
  rw [hW, one_pow, mul_one, one_div, inv_mul_lt_iff₀ (by positivity)] at h
  let z := P.eval (e (0 : ZMod N))
  have hz : z ≠ 0 := by
    intro hz
    change (∑ x, ‖P.eval (e x)‖ ^ 2 * W x ^ 2) < K ^ 2 * ‖z‖ ^ 2 at h
    rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero] at h
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => by positivity)) h
  refine ⟨C z⁻¹ * P, ?_, ?_, ?_⟩
  · rw [degree_C_mul (inv_ne_zero hz)]
    exact hd
  · rw [eval_mul, eval_C]
    exact inv_mul_cancel₀ hz
  · have hz' := norm_pos_iff.mpr hz
    simp only [eval_mul, eval_C, norm_mul, norm_inv, mul_pow, inv_pow, mul_assoc,
      ← Finset.mul_sum]
    rw [inv_mul_le_iff₀ (by positivity), mul_comm (‖z‖ ^ 2)]
    exact h.le

/-- An orthogonal pair on the finite cycle with normalized values and bounded energies. -/
lemma cycle_pair (k : ℕ) (hk : 1 ≤ k) (hN : k < N) (a : ℂ) (Wp Wm : ZMod N → ℝ)
    (hWp : ∀ x, 0 < Wp x) (hWm : ∀ x, 0 < Wm x) (hWp0 : Wp 0 = 1) (hWm0 : Wm 0 = 1)
    (κ : ℝ) (hκ : 0 < κ) (hrel : ∀ x, Wm x * ‖e x - a‖ ^ k = κ * Wp x)
    (H : ℝ) (hH : 1 ≤ H)
    (hp1 : ∀ x, Wp (x + 1) ≤ H * Wp x) (hp2 : ∀ x, Wp x ≤ H * Wp (x + 1))
    (hm1 : ∀ x, Wm (x + 1) ≤ H * Wm x) (hm2 : ∀ x, Wm x ≤ H * Wm (x + 1))
    (K : ℝ) (hK : 0 < K) (hK2 : K ^ 2 = (2 * (k : ℝ) + 3) * H ^ (4 * k)) :
    ∃ f y : ZMod N → ℂ, f 0 = 1 ∧ y 0 = 1 ∧
      (∑ x, (‖f x‖ * Wp x) ^ 2) ≤ K ^ 2 ∧
      (∑ x, (‖y x‖ * (Wm x)⁻¹) ^ 2) ≤ K ^ 2 ∧
      ∀ m, ∑ x, f x * y (x + m) = 0 := by
  have hH0 : 0 < H := lt_of_lt_of_le one_pos hH
  obtain ⟨d, hd, hP, hQ⟩ := key_of_degree k hk hN a Wp Wm hWp hWm κ hκ hrel H hH
    hp1 hp2 hm1 hm2 (1 / K ^ 2) (by positivity) (by rw [hK2]; field_simp; exact le_rfl)
  obtain ⟨P, hPd, hP0, hPf⟩ := normalized_polynomial d Wp hWp0 K hK hP
  obtain ⟨Q, hQd, hQ0, hQf⟩ := normalized_polynomial (N - d) (fun x => (Wm x)⁻¹)
    (by simp [hWm0]) K hK hQ
  refine ⟨fun x => P.eval (e x), fun x => conj (e x ^ d * Q.eval (e x)), hP0,
    by rw [e_zero] at hQ0; simp [e_zero, hQ0], hPf, ?_, ?_⟩
  · simpa only [RCLike.norm_conj, norm_mul, norm_pow, norm_e, one_pow, one_mul] using hQf
  · intro m
    have ht (x : ZMod N) :
        P.eval (e x) * conj (e (x + m) ^ d * Q.eval (e (x + m))) =
          conj (e m ^ d) * (P.eval (e x) * conj (e x ^ d *
            (Q.comp (C (e m) * X)).eval (e x))) := by
      rw [eval_shift, e_add]
      simp only [map_mul, map_pow]
      ring
    rw [Finset.sum_congr rfl (fun x _ => ht x), ← Finset.mul_sum,
      orth P _ d hd hPd (degree_shift Q _ _ hQd), mul_zero]

end cycle

/-- The polynomial denominator of Remark 9. -/
def decayFactor (k : ℕ) (n : ℤ) : ℝ := (1 + (n : ℝ) ^ 2) ^ ((k : ℝ) / 4)

section radii
variable {N : ℕ} [NeZero N]

/-- On the cycle this factor is `exp ((k/2) Λ)`. -/
def radiusFactor (k : ℕ) (x : ZMod N) : ℝ := (rr x ^ 2) ^ ((k : ℝ) / 4)

lemma radiusFactor_one_le (k : ℕ) (x : ZMod N) : 1 ≤ radiusFactor k x :=
  Real.one_le_rpow (one_le_pow₀ (rr_ge_one x)) (by positivity)

lemma decayFactor_le_radiusFactor (k : ℕ) (n : ℤ) (hn : 2 * |n| ≤ (N : ℤ)) :
    decayFactor k n ≤ radiusFactor k (n : ZMod N) :=
  Real.rpow_le_rpow (by positivity) (rr_growth n hn) (by positivity)

lemma radiusFactor_sq (k : ℕ) (x : ZMod N) : radiusFactor k x ^ 2 = rr x ^ k := by
  unfold radiusFactor
  rw [← Real.rpow_mul_natCast (sq_nonneg _), ← Real.rpow_natCast_mul (rr_pos x).le,
    ← Real.rpow_natCast (rr x) k]
  congr 1
  push_cast
  ring

lemma radiusFactor_step (k : ℕ) (x : ZMod N) :
    radiusFactor k (x + 1) ≤ Real.exp ((k : ℝ) / 2) * radiusFactor k x ∧
    radiusFactor k x ≤ Real.exp ((k : ℝ) / 2) * radiusFactor k (x + 1) := by
  have step (u v : ZMod N) (h : rr u ^ 2 ≤ Real.exp 2 * rr v ^ 2) :
      radiusFactor k u ≤ Real.exp ((k : ℝ) / 2) * radiusFactor k v := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) h (by positivity : 0 ≤ (k : ℝ) / 4)
    rw [Real.mul_rpow (Real.exp_pos _).le (sq_nonneg _), ← Real.exp_mul,
      show 2 * ((k : ℝ) / 4) = k / 2 by ring] at h1
    exact h1
  exact ⟨step _ _ (rr_sq_step x).1, step _ _ (rr_sq_step x).2⟩

/-- The finite pair with the degree-`k` multiplier and a normalized positive weight. -/
lemma cycle_pair_decay (k : ℕ) (hk : 1 ≤ k) (hN : k < N)
    (ω : ZMod N → ℝ) (hω : ∀ x, 0 < ω x) (hω0 : ω 0 = 1)
    (C : ℝ) (hC : 1 ≤ C) (h1 : ∀ x, ω (x + 1) ≤ C * ω x) (h2 : ∀ x, ω x ≤ C * ω (x + 1))
    (K : ℝ) (hK : 0 < K) (hK2 : K ^ 2 = (2 * (k : ℝ) + 3) * (Real.exp (k / 2) * C) ^ (4 * k)) :
    ∃ f y : ZMod N → ℂ, f 0 = 1 ∧ y 0 = 1 ∧
      (∑ x, (‖f x‖ * ω x * radiusFactor k x) ^ 2) ≤ K ^ 2 ∧
      (∑ x, (‖y x‖ / ω x * radiusFactor k x) ^ 2) ≤ K ^ 2 ∧
      ∀ m, ∑ x, f x * y (x + m) = 0 := by
  let ρ := radiusFactor (N := N) k
  let R := Real.exp ((k : ℝ) / 2)
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
  have hρ (x) : 0 < ρ x := lt_of_lt_of_le one_pos (radiusFactor_one_le k x)
  have hρ0 : ρ 0 = 1 := by simp [ρ, radiusFactor, rr_zero]
  have step (u v : ZMod N) (hw : ω u ≤ C * ω v) (hr : ρ u ≤ R * ρ v) :
      ω u * ρ u ≤ R * C * (ω v * ρ v) := by
    calc
      ω u * ρ u ≤ (C * ω v) * (R * ρ v) :=
        mul_le_mul hw hr (hρ _).le (mul_nonneg hC0.le (hω _).le)
      _ = _ := by ring
  have step' (u v : ZMod N) (hw : ω u ≤ C * ω v) (hr : ρ v ≤ R * ρ u) :
      ω u * (ρ u)⁻¹ ≤ R * C * (ω v * (ρ v)⁻¹) := by
    have hi : (ρ u)⁻¹ ≤ R * (ρ v)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (hρ u), mul_assoc, mul_comm (ρ v)⁻¹, ← mul_assoc,
        ← div_eq_mul_inv, one_le_div (hρ v)]
      exact hr
    calc
      ω u * (ρ u)⁻¹ ≤ (C * ω v) * (R * (ρ v)⁻¹) :=
        mul_le_mul hw hi (inv_pos.mpr (hρ _)).le (mul_nonneg hC0.le (hω _).le)
      _ = _ := by ring
  have hN0 := N_pos (N := N)
  obtain ⟨f, y, hf0, hy0, hf, hy, hsum⟩ := cycle_pair k hk hN (aa N : ℂ)
    (fun x => ω x * ρ x) (fun x => ω x * (ρ x)⁻¹)
    (fun x => mul_pos (hω x) (hρ x)) (fun x => mul_pos (hω x) (inv_pos.mpr (hρ x)))
    (by rw [hω0, hρ0, mul_one]) (by rw [hω0, hρ0, inv_one, mul_one])
    ((4 / (N : ℝ)) ^ k) (by positivity)
    (by
      intro x
      have hdist : ‖e x - (aa N : ℂ)‖ = rr x * (4 / (N : ℝ)) := by unfold rr; field_simp
      have hs : ρ x ^ 2 = rr x ^ k := radiusFactor_sq k x
      have := hρ x
      rw [hdist, mul_pow, ← hs]
      field_simp)
    (R * C) (one_le_mul_of_one_le_of_one_le hR hC)
    (fun x => step _ _ (h1 x) (radiusFactor_step k x).1)
    (fun x => step _ _ (h2 x) (radiusFactor_step k x).2)
    (fun x => step' _ _ (h1 x) (radiusFactor_step k x).2)
    (fun x => step' _ _ (h2 x) (radiusFactor_step k x).1) K hK hK2
  refine ⟨f, y, hf0, hy0, ?_, ?_, hsum⟩
  · simpa only [mul_assoc] using hf
  · simpa only [mul_inv, inv_inv, div_eq_mul_inv, mul_assoc] using hy

end radii

section moment
variable {N : ℕ} [NeZero N]

/-- A uniform moment bound for the absolute correlation. It follows from the two
weighted energy bounds and `2 a b ≤ a² + b²`. -/
lemma cycle_correlation_moment (k : ℕ) (ω : ZMod N → ℝ) (hω : ∀ x, 0 < ω x)
    (C : ℝ) (hC : 1 ≤ C) (h1 : ∀ x, ω (x + 1) ≤ C * ω x) (h2 : ∀ x, ω x ≤ C * ω (x + 1))
    (K : ℝ) (f y : ZMod N → ℂ)
    (hf : (∑ x, (‖f x‖ * ω x * radiusFactor k x) ^ 2) ≤ K ^ 2)
    (hy : (∑ x, (‖y x‖ / ω x * radiusFactor k x) ^ 2) ≤ K ^ 2) (m : ℤ) :
    ∑ x, ‖f x * y (x + (m : ZMod N))‖ * radiusFactor k x ≤ K ^ 2 * C ^ m.natAbs := by
  let A := fun x => ‖f x‖ * ω x * radiusFactor k x
  let B := fun x => ‖y x‖ / ω x * radiusFactor k x
  let σ := Equiv.addRight (m : ZMod N)
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  have hr (x : ZMod N) : 0 < radiusFactor k x :=
    lt_of_lt_of_le one_pos (radiusFactor_one_le k x)
  have ht (x : ZMod N) :
      ‖f x * y (x + (m : ZMod N))‖ * radiusFactor k x ≤
        (A x ^ 2 + B (σ x) ^ 2) / 2 * C ^ m.natAbs := by
    have ha : 0 ≤ A x := mul_nonneg (mul_nonneg (norm_nonneg _) (hω x).le) (hr x).le
    have hb : 0 ≤ B (σ x) :=
      mul_nonneg (div_nonneg (norm_nonneg _) (hω (σ x)).le) (hr (σ x)).le
    have hw : ω (σ x) / ω x ≤ C ^ m.natAbs := (div_le_iff₀ (hω x)).mpr (iter_int hC h1 h2 m x)
    calc
      ‖f x * y (x + (m : ZMod N))‖ * radiusFactor k x =
          A x * B (σ x) * (ω (σ x) / ω x) / radiusFactor k (σ x) := by
        have hw1 := hω x
        have hw2 := hω (σ x)
        have hr2 := hr (σ x)
        change ‖f x * y (σ x)‖ * radiusFactor k x = _
        simp only [A, B, norm_mul]
        field_simp
      _ ≤ A x * B (σ x) * (ω (σ x) / ω x) :=
        div_le_self (mul_nonneg (mul_nonneg ha hb) (div_nonneg (hω _).le (hω _).le))
          (radiusFactor_one_le _ _)
      _ ≤ A x * B (σ x) * C ^ m.natAbs :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg ha hb)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A x - B (σ x))]) (by positivity)
  calc
    _ ≤ ∑ x, (A x ^ 2 + B (σ x) ^ 2) / 2 * C ^ m.natAbs := Finset.sum_le_sum fun x _ => ht x
    _ = ((∑ x, A x ^ 2) + ∑ x, B x ^ 2) / 2 * C ^ m.natAbs := by
      rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp σ (fun x => B x ^ 2)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change (∑ x, A x ^ 2) ≤ K ^ 2 at hf
      change (∑ x, B x ^ 2) ≤ K ^ 2 at hy
      linarith

end moment

/-- Real-valued change of summation to a complete interval of representatives. -/
lemma sum_Ico_zmod_real (M : ℕ) (hM : 2 ≤ M) [NeZero (4 * M)] (g : ZMod (4 * M) → ℝ) :
    ∑ n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M), g ((n : ℤ) : ZMod (4 * M)) = ∑ x, g x := by
  simpa only [Complex.re_sum, Complex.ofReal_re] using
    congrArg Complex.re (sum_Ico_zmod M hM (fun x => (g x : ℂ)))

/-- Lift the finite pair to the integers. The last estimate retains the full
weight `decayFactor k` on the absolute value of the product. -/
lemma finite_pair_decay (k : ℕ) (hk : 1 ≤ k) (w : ℤ → ℝ) (hw : ∀ n, 0 < w n) (hw0 : w 0 = 1)
    (C : ℝ) (hC : 1 ≤ C) (h1 : ∀ n, w (n + 1) ≤ C * w n) (h2 : ∀ n, w n ≤ C * w (n + 1))
    (K : ℝ) (hK : 0 < K) (hK2 : K ^ 2 = (2 * (k : ℝ) + 3) * (Real.exp (k / 2) * C) ^ (4 * k))
    (M : ℕ) (hM : 2 ≤ M) (hN : k < 4 * M) :
    ∃ F Y : ℤ → ℂ, F 0 = 1 ∧ Y 0 = 1 ∧
      (∀ n : ℤ, |n| ≤ M → ‖F n‖ * w n * decayFactor k n ≤ K) ∧
      (∀ n : ℤ, |n| ≤ M → ‖Y n‖ / w n * decayFactor k n ≤ K) ∧
      (∀ m : ℤ, ∑ n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M), F n * Y (n + m) = 0) ∧
      (∀ m : ℤ, ∑ n ∈ Finset.Ico (-(2 * M : ℤ)) (2 * M),
        ‖F n * Y (n + m)‖ * decayFactor k n ≤ K ^ 2 * C ^ m.natAbs) := by
  have : NeZero (4 * M) := ⟨by omega⟩
  let ω : ZMod (4 * M) → ℝ := fun x => w (tri M x)
  have hω : ∀ x, 0 < ω x := fun x => hw _
  have hω0 : ω 0 = 1 := by simp only [ω, tri_zero M hM, hw0]
  have hω1 (x) : ω (x + 1) ≤ C * ω x := by
    simp only [ω]
    rcases tri_step M hM x with h | h
    · rw [h]; exact h1 _
    · rw [h]
      have := h2 (tri M x - 1)
      rwa [sub_add_cancel] at this
  have hω2 (x) : ω x ≤ C * ω (x + 1) := by
    simp only [ω]
    rcases tri_step M hM x with h | h
    · rw [h]; exact h2 _
    · rw [h]
      have := h1 (tri M x - 1)
      rwa [sub_add_cancel] at this
  obtain ⟨f, y, hf0, hy0, hf, hy, hsum⟩ :=
    cycle_pair_decay k hk hN ω hω hω0 C hC hω1 hω2 K hK hK2
  have bd (A : ZMod (4 * M) → ℝ) (hA : ∀ x, 0 ≤ A x)
      (hE : ∑ x, (A x * radiusFactor k x) ^ 2 ≤ K ^ 2) (n : ℤ) (hn : |n| ≤ M) :
      A (n : ZMod (4 * M)) * decayFactor k n ≤ K := by
    have hD := decayFactor_le_radiusFactor (N := 4 * M) k n (by omega)
    refine (mul_le_mul_of_nonneg_left hD (hA _)).trans (le_of_sq_le_sq ?_ hK.le)
    exact (Finset.single_le_sum (f := fun x => (A x * radiusFactor k x) ^ 2)
      (fun x _ => sq_nonneg _) (mem_univ (n : ZMod (4 * M)))).trans hE
  refine ⟨fun n => f (n : ZMod (4 * M)), fun n => y (n : ZMod (4 * M)), by simp [hf0],
    by simp [hy0], ?_, ?_, ?_, ?_⟩
  · intro n hn
    have h := bd (fun x => ‖f x‖ * ω x) (fun x => mul_nonneg (norm_nonneg _) (hω x).le) hf n hn
    simpa only [ω, tri_cast M hM n hn] using h
  · intro n hn
    have h := bd (fun x => ‖y x‖ / ω x) (fun x => div_nonneg (norm_nonneg _) (hω x).le) hy n hn
    simpa only [ω, tri_cast M hM n hn] using h
  · intro m
    have h := sum_Ico_zmod M hM (fun x => f x * y (x + (m : ZMod (4 * M))))
    rw [hsum] at h
    simpa only [Int.cast_add] using h
  · intro m
    have h := cycle_correlation_moment k ω hω C hC hω1 hω2 K f y hf hy m
    rw [← sum_Ico_zmod_real M hM] at h
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) h
    rw [Finset.mem_Ico] at hn
    simp only [Int.cast_add]
    exact mul_le_mul_of_nonneg_left (decayFactor_le_radiusFactor k n
      (by rw [← abs_two, ← abs_mul, abs_le]; constructor <;> omega)) (norm_nonneg _)

/-- Every fixed threshold is exceeded by the polynomial denominator outside a finite set. -/
lemma decayFactor_large (k : ℕ) (hk : 1 ≤ k) (R : ℝ) (hR : 0 < R) :
    ∃ s : Finset ℤ, ∀ n ∉ s, R ≤ decayFactor k n := by
  obtain ⟨M, hM⟩ := exists_nat_gt (R ^ 4)
  refine ⟨Finset.Icc (-(M : ℤ)) M, fun n hn => ?_⟩
  have hmn : (M : ℝ) < |(n : ℝ)| := by
    have hmn' : (M : ℤ) < |n| := by
      by_contra! h
      exact hn (Finset.mem_Icc.mpr (abs_le.mp h))
    exact_mod_cast hmn'
  have hpow : decayFactor k n ^ 4 = (1 + (n : ℝ) ^ 2) ^ k := by
    unfold decayFactor
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast _ k]
    congr 1
    push_cast
    ring
  have hD : 0 < decayFactor k n := by unfold decayFactor; positivity
  apply (pow_le_pow_iff_left₀ hR.le hD.le (by decide : (4 : ℕ) ≠ 0)).mp
  rw [hpow]
  calc
    R ^ 4 ≤ |(n : ℝ)| := (hM.trans hmn).le
    _ ≤ 1 + (n : ℝ) ^ 2 := by rw [abs_le]; constructor <;> nlinarith
    _ ≤ _ := le_self_pow₀ (by linarith [sq_nonneg (n : ℝ)]) (by omega)

/-- Uniform tails pass vanishing sums to the pointwise limit. This argument also
handles `k = 1, 2`, for which taking the product of the two pointwise bounds alone
would not give a summable majorant. -/
lemma hasSum_zero_of_moment {α : Type*} {l : Filter α} [l.NeBot]
    (k : ℕ) (hk : 1 ≤ k) (S : α → Finset ℤ) (hS : ∀ n : ℤ, ∀ᶠ i in l, n ∈ S i)
    (F : α → ℤ → ℂ) (f : ℤ → ℂ) (hf : ∀ n, Tendsto (fun i => F i n) l (𝓝 (f n)))
    (hsum : ∀ i, ∑ n ∈ S i, F i n = 0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ i, ∑ n ∈ S i, ‖F i n‖ * decayFactor k n ≤ C) :
    HasSum f 0 := by
  change Tendsto (fun s : Finset ℤ => ∑ n ∈ s, f n) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let R := (C + 1) / ε
  have hR : 0 < R := by unfold R; positivity
  have hsmall : C / R < ε := by
    rw [div_lt_iff₀ hR]
    unfold R
    rw [mul_div_cancel₀ _ hε.ne']
    linarith
  obtain ⟨s₀, hs₀⟩ := decayFactor_large k hk R hR
  filter_upwards [eventually_ge_atTop s₀] with s hs
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hsmall
  have hlim : Tendsto (fun i => ∑ n ∈ s, F i n) l (𝓝 (∑ n ∈ s, f n)) :=
    tendsto_finsetSum _ (fun n _ => hf n)
  refine le_of_tendsto hlim.norm ?_
  have hev : ∀ᶠ i in l, ∀ n ∈ s, n ∈ S i := (eventually_all_finset s).mpr fun n _ => hS n
  filter_upwards [hev] with i hi
  have hsub : s ⊆ S i := fun n hn => hi n hn
  have htail : ∑ n ∈ S i \ s, F i n = -(∑ n ∈ s, F i n) :=
    eq_neg_of_add_eq_zero_left (by rw [Finset.sum_sdiff hsub, hsum])
  rw [← norm_neg, ← htail, le_div_iff₀ hR]
  calc
    _ ≤ (∑ n ∈ S i \ s, ‖F i n‖) * R :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) hR.le
    _ ≤ ∑ n ∈ S i \ s, ‖F i n‖ * decayFactor k n := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hs₀ n ?_) (norm_nonneg _)
      exact fun h => (Finset.mem_sdiff.mp hn).2 (hs h)
    _ ≤ ∑ n ∈ S i, ‖F i n‖ * decayFactor k n :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun n _ _ => by
        unfold decayFactor
        positivity)
    _ ≤ C := hbound i

/-- **Remark 9.** Any positive integer degree gives the prescribed polynomial
decay, with the constant `√(2k + 3) exp (2k (L + k/2))`. -/
theorem exists_pair_decay (φ : ℤ → ℝ) (L : ℝ) (hφ : ∀ n, |φ (n + 1) - φ n| ≤ L)
    (k : ℕ) (hk : 1 ≤ k) :
    let K := Real.sqrt (2 * (k : ℝ) + 3) * Real.exp (2 * (k : ℝ) * (L + k / 2))
    ∃ f y : ℤ → ℂ, f 0 = 1 ∧ y 0 = 1 ∧
      (∀ n : ℤ, ‖f n‖ ≤ K * Real.exp (φ 0 - φ n) / (1 + (n : ℝ) ^ 2) ^ ((k : ℝ) / 4)) ∧
      (∀ n : ℤ, ‖y n‖ ≤ K * Real.exp (φ n - φ 0) / (1 + (n : ℝ) ^ 2) ^ ((k : ℝ) / 4)) ∧
      (∀ m : ℤ, Summable (fun n : ℤ => ‖f n * y (n + m)‖) ∧
        HasSum (fun n : ℤ => f n * y (n + m)) 0) := by
  classical
  intro K
  let w := fun n => Real.exp (φ n - φ 0)
  let C := Real.exp L
  have hw (n) : 0 < w n := Real.exp_pos _
  have hw0 : w 0 = 1 := by simp [w]
  have hC : 1 ≤ C := Real.one_le_exp_iff.mpr ((abs_nonneg _).trans (hφ 0))
  have h1 (n : ℤ) : w (n + 1) ≤ C * w n := by
    simp only [w, C, ← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (hφ n)).2]
  have h2 (n : ℤ) : w n ≤ C * w (n + 1) := by
    simp only [w, C, ← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (hφ n)).1]
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK2 : K ^ 2 = (2 * (k : ℝ) + 3) * (Real.exp (k / 2) * C) ^ (4 * k) := by
    dsimp only [K, C]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul, ← Real.exp_add,
      ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  let M (i : ℕ) := i + k + 2
  choose F Y hF0 hY0 hF hY hsum hmom using fun i : ℕ =>
    finite_pair_decay k hk w hw hw0 C hC h1 h2 K hK hK2 (M i) (by unfold M; omega)
      (by unfold M; omega)
  let 𝓤 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hle : (𝓤 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  have ev (n : ℤ) : ∀ᶠ i in (𝓤 : Filter ℕ), |n| ≤ (M i : ℤ) := by
    apply hle
    filter_upwards [eventually_ge_atTop n.natAbs] with i hi
    rw [Int.abs_eq_natAbs]
    unfold M
    omega
  have hD (n : ℤ) : 0 < decayFactor k n := by unfold decayFactor; positivity
  have hFb (n : ℤ) : ∀ᶠ i in (𝓤 : Filter ℕ),
      ‖F i n‖ ≤ K * Real.exp (φ 0 - φ n) / decayFactor k n := by
    filter_upwards [ev n] with i hi
    have he : Real.exp (φ 0 - φ n) = (w n)⁻¹ := by
      dsimp only [w]
      rw [← Real.exp_neg, neg_sub]
    rw [le_div_iff₀ (hD n), he, ← div_eq_mul_inv, le_div_iff₀ (hw n), mul_right_comm]
    exact hF i n hi
  have hYb (n : ℤ) : ∀ᶠ i in (𝓤 : Filter ℕ),
      ‖Y i n‖ ≤ K * Real.exp (φ n - φ 0) / decayFactor k n := by
    filter_upwards [ev n] with i hi
    rw [le_div_iff₀ (hD n)]
    have h := hY i n hi
    rwa [div_mul_eq_mul_div, div_le_iff₀ (hw n)] at h
  have lim (G : ℕ → ℂ) (R : ℝ) (h : ∀ᶠ i in (𝓤 : Filter ℕ), ‖G i‖ ≤ R) :
      ∃ z, Tendsto G 𝓤 (𝓝 z) := by
    have hc := isCompact_closedBall (0 : ℂ) R
    obtain ⟨z, _, hz⟩ := hc.ultrafilter_le_nhds' (𝓤.map G) (by
      rw [Ultrafilter.mem_map]
      filter_upwards [h] with i hi
      simpa using hi)
    exact ⟨z, hz⟩
  choose f hf using fun n => lim (fun i => F i n) _ (hFb n)
  choose y hy using fun n => lim (fun i => Y i n) _ (hYb n)
  refine ⟨f, y, ?_, ?_, fun n => le_of_tendsto (hf n).norm (hFb n),
    fun n => le_of_tendsto (hy n).norm (hYb n), ?_⟩
  · exact tendsto_nhds_unique (hf 0) (by simp only [hF0]; exact tendsto_const_nhds)
  · exact tendsto_nhds_unique (hy 0) (by simp only [hY0]; exact tendsto_const_nhds)
  · intro m
    let S (i : ℕ) := Finset.Ico (-(2 * M i : ℤ)) (2 * M i)
    have hS (n : ℤ) : ∀ᶠ i in (𝓤 : Filter ℕ), n ∈ S i := by
      filter_upwards [ev n] with i hi
      rw [abs_le] at hi
      simp only [S, Finset.mem_Ico, M] at hi ⊢
      omega
    have hC0 : 0 < C := Real.exp_pos _
    have h := hasSum_zero_of_moment k hk S hS (fun i n => F i n * Y i (n + m))
      (fun n => f n * y (n + m)) (fun n => (hf n).mul (hy (n + m)))
      (fun i => hsum i m) (K ^ 2 * C ^ m.natAbs) (by positivity) (fun i => hmom i m)
    exact ⟨h.summable.norm, h⟩

end TI
