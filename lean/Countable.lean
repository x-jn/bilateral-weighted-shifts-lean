module

public import Extensions

@[expose] public section

/-!
# The family of weights in Remark 15

Theorem 6.1 of Esterle and Volberg concerns the Fréchet intersection. We verify the
weights, the cofinal passage to integers in the squared norms and the translation
statement for each individual Hilbert space.
-/

noncomputable section

namespace TI.Family

/-- The logarithm of the weight, with the real parameter used in the intersection. -/
def exponent (β q : ℝ) (n : ℤ) :=
  if n < 0 then q * (-(n : ℝ)) ^ β / 2 else -(n : ℝ) / Real.log (n + 2)

def weight (β q : ℝ) (n : ℤ) := Real.exp (exponent β q n)

lemma weight_pos (β q : ℝ) (n : ℤ) : 0 < weight β q n := Real.exp_pos _

lemma weight_mono (β : ℝ) {p q : ℝ} (hpq : p ≤ q) (n : ℤ) : weight β p n ≤ weight β q n := by
  unfold weight exponent
  apply Real.exp_le_exp.mpr
  split_ifs with hn
  · have hn' : 0 < -(n : ℝ) := neg_pos.mpr (by exact_mod_cast hn)
    gcongr
  · exact le_rfl

private lemma right_step (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (x + 1) / Real.log (x + 1 + 2) - x / Real.log (x + 2) ∧
      (x + 1) / Real.log (x + 1 + 2) - x / Real.log (x + 2) ≤ 1 / Real.log 2 := by
  have ha : 0 < x + 2 := by linarith
  have hb : 0 < x + 1 + 2 := by linarith
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hₐ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ x + 2)
  have hₐ' := h₂.trans_le hₐ
  have hᵦ := Real.log_le_log ha (by linarith : x + 2 ≤ x + 1 + 2)
  constructor
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', show (x+1+2)/(x+2)-1 = (x+2)⁻¹ by field_simp; ring] at hlog
    have hu := Real.one_sub_inv_le_log_of_pos ha
    have hv : x * (x+2)⁻¹ ≤ 1 - (x+2)⁻¹ := by field_simp; linarith
    rw [sub_nonneg, div_le_div_iff₀ hₐ' (hₐ'.trans_le hᵦ)]
    nlinarith [mul_le_mul_of_nonneg_left hlog hx]
  · calc
      _ ≤ (x + 1) / Real.log (x + 2) - x / Real.log (x + 2) :=
        sub_le_sub (div_le_div_of_nonneg_left (by linarith : 0 ≤ x + 1) hₐ' hᵦ) le_rfl
      _ = 1 / Real.log (x + 2) := by rw [← sub_div]; ring
      _ ≤ _ := one_div_le_one_div_of_le h₂ hₐ

/-- The explicit bound applies also to the steps passing through zero. -/
theorem exponent_step {β q : ℝ} (hβ : 1 / 2 < β) (hβ' : β < 1) (hq : 1 ≤ q) (n : ℤ) :
    |exponent β q (n + 1) - exponent β q n| ≤ max (q / 2) (1 / Real.log 2) := by
  have hb : 0 < β := by linarith
  have hq0 : 0 ≤ q := by linarith
  by_cases hn : 0 ≤ n
  · have hr := right_step n (by exact_mod_cast hn)
    simp only [exponent, ite_eq_right (not_lt.mpr hn), ite_eq_right (show ¬n + 1 < 0 by omega),
      Int.cast_add, Int.cast_one, neg_div]
    rw [neg_sub_neg, abs_sub_comm, abs_of_nonneg hr.1]
    exact hr.2.trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    by_cases he : n = -1
    · subst n
      simp [exponent, abs_of_nonneg (by positivity : 0 ≤ q/2)]
    have hn' : n + 1 < 0 := by omega
    have h : 0 ≤ -((n : ℝ) + 1) := by exact_mod_cast (by omega : 0 ≤ -(n + 1))
    have h1 := Real.rpow_add_le_add_rpow h zero_le_one hb.le hβ'.le
    have h2 := Real.rpow_le_rpow h (le_add_of_nonneg_right zero_le_one) hb.le
    rw [show -((n : ℝ) + 1) + 1 = -(n : ℝ) by ring, Real.one_rpow] at h1
    rw [show -((n : ℝ) + 1) + 1 = -(n : ℝ) by ring] at h2
    simp only [exponent, ite_eq_left hn', ite_eq_left (lt_of_not_ge hn), Int.cast_add, Int.cast_one]
    rw [abs_of_nonpos]
    · nlinarith [mul_le_mul_of_nonneg_left h1 hq0]
    · nlinarith [mul_le_mul_of_nonneg_left h2 hq0]

/-- Both adjacent ratios are bounded by the same constant. -/
theorem ratios {β q : ℝ} (hβ : 1 / 2 < β) (hβ' : β < 1) (hq : 1 ≤ q) :
    ∃ C : ℝ, (∀ n, weight β q (n + 1) ≤ C * weight β q n) ∧
      ∀ n, weight β q n ≤ C * weight β q (n + 1) := by
  refine ⟨Real.exp (max (q/2) (1 / Real.log 2)), ?_, ?_⟩
  · intro n
    unfold weight
    rw [← Real.exp_add, Real.exp_le_exp]
    exact (sub_le_iff_le_add).mp (abs_le.mp (exponent_step hβ hβ' hq n)).2
  · intro n
    unfold weight
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp (exponent_step hβ hβ' hq n)).1]

/-- Each single weighted Hilbert space has a proper nonzero translation-invariant subspace. -/
theorem individual {β q : ℝ} (hβ : 1 / 2 < β) (hβ' : β < 1) (hq : 1 ≤ q) :
    ∃ T : ℤ → Lp 2 →L[ℂ] Lp 2,
      (∀ k x n, T k x n / (weight β q n : ℂ) = x (n - k) / (weight β q (n - k) : ℂ)) ∧
      T 0 = ContinuousLinearMap.id ℂ _ ∧ (∀ k l, T k ∘L T l = T (k + l)) ∧
      ∃ M : Submodule ℂ (Lp 2), IsClosed (M : Set (Lp 2)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ k, T k '' (M : Set (Lp 2)) = M := by
  obtain ⟨C, h₁, h₂⟩ := ratios hβ hβ' hq
  exact lp_translation_action 2 _ (weight_pos β q) C h₁ h₂

/-- Squared summands as in the space E_β of Esterle and Volberg. -/
def term (β p : ℝ) (x : ℤ → ℂ) (n : ℤ) :=
  ‖x n‖ ^ 2 * Real.exp (if n < 0 then p * (-(n : ℝ)) ^ β else -2 * n / Real.log (n + 2))

/-- Squaring the norm accounts for the factor one half on the negative side. -/
theorem term_eq (β p : ℝ) (x : ℤ → ℂ) (n : ℤ) :
    term β p x n = (‖x n‖ * weight β p n) ^ 2 := by
  unfold term weight exponent
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  split_ifs <;> congr 2 <;> ring

/-- Every squared seminorm in the real-indexed definition is dominated, term by term,
by one with an integer index. The two families induce the same topology. -/
theorem cofinal (β p : ℝ) (hp : 1 ≤ p) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ x : ℤ → ℂ, ∀ n : ℤ,
      term β p x n ≤ (‖x n‖ * weight β q n) ^ 2 := by
  obtain ⟨q,hq⟩ := exists_nat_ge p
  refine ⟨q, by exact_mod_cast hp.trans hq, fun x n => ?_⟩
  rw [term_eq]
  have h := (weight_pos β p n).le
  gcongr
  exact weight_mono β hq n

/-- Positive integers are cofinal among the real parameters of the intersection. -/
theorem intersection_iff (β : ℝ) (x : ℤ → ℂ) :
    (∀ p : ℝ, 1 ≤ p → Summable (term β p x)) ↔
    ∀ q : ℕ, 1 ≤ q → Summable (fun n => (‖x n‖ * weight β q n) ^ 2) := by
  constructor
  · intro h q hq
    exact (h q (by exact_mod_cast hq)).congr (term_eq β q x)
  · intro h p hp
    obtain ⟨q,hq,hle⟩ := cofinal β p hp
    exact Summable.of_nonneg_of_le (fun n => by rw [term_eq]; positivity) (hle x) (h q hq)

/-- On this intersection, each real-indexed squared norm is bounded by one of the
integer-indexed squared norms. -/
theorem seminorm_bound (β p : ℝ) (hp : 1 ≤ p) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ x : ℤ → ℂ, (∀ r : ℝ, 1 ≤ r → Summable (term β r x)) →
      (∑' n, term β p x n) ≤ ∑' n, (‖x n‖ * weight β q n) ^ 2 := by
  obtain ⟨q,hq,hle⟩ := cofinal β p hp
  refine ⟨q, hq, fun x hx => ?_⟩
  exact (hx p hp).tsum_le_tsum (hle x) ((intersection_iff β x).mp hx q hq)

end TI.Family
