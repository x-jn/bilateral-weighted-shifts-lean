module

public import Mathlib

@[expose] public section

/-!
# A spectral cut for the diagonal block of a commuting operator

Taking a positive root of the Gram operator lets us use vector inequalities,
even when the original products are singular. The inverse power on the upper
spectral band is extended continuously across zero before applying the
continuous functional calculus.
-/

noncomputable section
namespace TI.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A continuous cutoff bounded between zero and one. -/
def ramp (x : ℝ) : ℝ := min 1 (max 0 x)

private lemma ramp_norm_le (x : ℝ) : ‖ramp x‖ ≤ 1 := by
  have hx : 0 ≤ ramp x := le_min zero_le_one (le_max_left _ _)
  rw [Real.norm_of_nonneg hx]
  exact min_le_left _ _

private lemma ramp_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  rw [ramp, max_eq_left hx, min_eq_right zero_le_one]

private lemma ramp_pos {x : ℝ} (hx : 0 < x) : 0 < ramp x :=
  lt_min zero_lt_one (hx.trans_le (le_max_right _ _))

private lemma cfc_ne_zero_at {L : H →L[ℂ] H} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ spectrum ℝ L)
    (hft : 0 < f t) : cfc f L ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr hft.ne').trans_le
    (norm_apply_le_norm_cfc f L ht hf.continuousOn (.of_nonneg hL)))

private lemma low_band {a : ℝ} (ha : 0 ≤ a) {R : H →L[ℂ] H}
    (hR : 0 ≤ R) (n : ℕ) (x : H) :
    ‖(R ^ n) (cfc (fun t => ramp (a - t)) R x)‖ ≤ a ^ n * ‖x‖ := by
  let l : ℝ → ℝ := fun t => ramp (a - t)
  have hl : Continuous l := by unfold l ramp; fun_prop
  have he : cfc (fun t => t ^ n * l t) R = R ^ n * cfc l R := by
    rw [cfc_mul (fun t : ℝ => t ^ n) l R (by fun_prop) hl.continuousOn,
      cfc_pow_id (R := ℝ) R n (.of_nonneg hR)]
  have hn : ‖R ^ n * cfc l R‖ ≤ a ^ n := by
    rw [← he]
    refine norm_cfc_le (pow_nonneg ha n) fun t ht => ?_
    rcases le_total t a with h | h
    · have ht₀ : 0 ≤ t := spectrum_nonneg_of_nonneg hR ht
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg ht₀ n)]
      exact (mul_le_of_le_one_right (pow_nonneg ht₀ n) (ramp_norm_le _)).trans
        (pow_le_pow_left₀ ht₀ h n)
    · rw [show l t = 0 from ramp_zero (sub_nonpos.mpr h), mul_zero, norm_zero]
      exact pow_nonneg ha n
  exact ((R ^ n * cfc l R).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg x))

private lemma high_band {b : ℝ} (hb : 0 < b) {R : H →L[ℂ] H}
    (hR : 0 ≤ R) (n : ℕ) (y : H) :
    ‖cfc (fun t => ramp (t - b)) R y‖ ≤ 1 / b ^ n * ‖(R ^ n) y‖ := by
  let g : ℝ → ℝ := fun t => ramp (t - b) / (max b t) ^ n
  have hm (t : ℝ) : 0 < (max b t) ^ n := pow_pos (hb.trans_le (le_max_left _ _)) _
  have hg : Continuous g := by
    exact Continuous.div (f := fun t => ramp (t - b)) (g := fun t => (max b t) ^ n)
      (by unfold ramp; fun_prop) (by fun_prop) (fun t => (hm t).ne')
  have he : cfc (fun t => ramp (t - b)) R = cfc g R * R ^ n := by
    calc
      _ = cfc (fun t => g t * t ^ n) R := by
        apply cfc_congr
        intro t _
        change ramp (t - b) = ramp (t - b) / (max b t) ^ n * t ^ n
        rcases le_total t b with h | h
        · rw [ramp_zero (sub_nonpos.mpr h), zero_div, zero_mul]
        · rw [max_eq_right h, div_mul_cancel₀ _ (pow_pos (hb.trans_le h) n).ne']
      _ = _ := by
        rw [cfc_mul g (fun t : ℝ => t ^ n) R hg.continuousOn (by fun_prop),
          cfc_pow_id (R := ℝ) R n (.of_nonneg hR)]
  have hn : ‖cfc g R‖ ≤ 1 / b ^ n := by
    refine norm_cfc_le (by positivity) fun t _ => ?_
    rw [show g t = ramp (t - b) / (max b t) ^ n from rfl, norm_div, Real.norm_of_nonneg (hm t).le]
    exact div_le_div₀ zero_le_one (ramp_norm_le _) (pow_pos hb n)
      (pow_le_pow_left₀ hb.le (le_max_left _ _) n)
  rw [he]
  exact ((cfc g R).le_opNorm ((R ^ n) y)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- A prescribed pair of interior thresholds can be used uniformly
for every positive root and every admissible zeroth block. -/
theorem cutoff_estimate {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (R B : H →L[ℂ] H) (n : ℕ) (K : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hB : ∀ u, ‖(R ^ n) (B u)‖ ≤ K * ‖(R ^ n) u‖) (x : H) :
    ‖cfc (fun u => ramp (u - b)) R (B (cfc (fun u => ramp (a - u)) R x))‖ ≤
      (K * ‖x‖) * (a / b) ^ n := by
  have hb := ha.trans hab
  let l : ℝ → ℝ := fun u => ramp (a - u)
  let h : ℝ → ℝ := fun u => ramp (u - b)
  calc
    ‖cfc h R (B (cfc l R x))‖ ≤ 1 / b ^ n * ‖(R ^ n) (B (cfc l R x))‖ :=
      high_band hb hR n _
    _ ≤ 1 / b ^ n * (K * (a ^ n * ‖x‖)) := by
      exact mul_le_mul_of_nonneg_left
        ((hB _).trans (mul_le_mul_of_nonneg_left (low_band ha.le hR n x) hK))
        (by positivity)
    _ = K * ‖x‖ * (a / b) ^ n := by rw [div_pow]; ring

/-- Overlapping cutoffs detect any spectral point strictly between
their thresholds. This gives witnesses for strict inclusions. -/
theorem cutoff_witness {L : H →L[ℂ] H} (hL : 0 ≤ L) {a c b : ℝ}
    (hc : c ∈ spectrum ℝ L) (hac : a < c) (hcb : c < b) :
    ∃ x, cfc (fun u => ramp (u - a)) L (cfc (fun u => ramp (b - u)) L x) ≠ 0 := by
  let h : ℝ → ℝ := fun u => ramp (u - a)
  let l : ℝ → ℝ := fun u => ramp (b - u)
  have hh : Continuous h := by unfold h ramp; fun_prop
  have hl : Continuous l := by unfold l ramp; fun_prop
  have hn := cfc_ne_zero_at hL (hh.mul hl) hc
    (mul_pos (ramp_pos (sub_pos.mpr hac)) (ramp_pos (sub_pos.mpr hcb)))
  change cfc (fun x => h x * l x) L ≠ 0 at hn
  rw [cfc_mul h l L hh.continuousOn hl.continuousOn] at hn
  by_contra! hz
  exact hn (ContinuousLinearMap.ext hz)

/-- Two distinct spectral values of a positive operator give continuous cutoffs
which are nonzero at the limit. The same cutoffs work for every positive
operator satisfying the displayed power estimate, with a common geometric rate. -/
theorem spectral_cut [Nontrivial H] {L : H →L[ℂ] H} (hL : 0 ≤ L)
    (hs : ∃ a b : ℝ, a ∈ spectrum ℝ L ∧ b ∈ spectrum ℝ L ∧ a < b) :
    ∃ (l h : ℝ → ℝ) (r : ℝ), Continuous l ∧ Continuous h ∧ 0 ≤ r ∧ r < 1 ∧
      cfc l L ≠ 0 ∧ cfc h L ≠ 0 ∧
      ∀ (R B : H →L[ℂ] H) (n : ℕ) (K : ℝ), 0 ≤ R → 0 ≤ K →
        (∀ u, ‖(R ^ n) (B u)‖ ≤ K * ‖(R ^ n) u‖) →
        ∀ x, ‖cfc h R (B (cfc l R x))‖ ≤ (K * ‖x‖) * r ^ n := by
  obtain ⟨s, t, hs, ht, hst⟩ := hs
  obtain ⟨a, hsa, hat⟩ := exists_between hst
  obtain ⟨b, hab, hbt⟩ := exists_between hat
  have ha : 0 < a := (spectrum_nonneg_of_nonneg hL hs).trans_lt hsa
  have hb := ha.trans hab
  let l : ℝ → ℝ := fun u => ramp (a - u)
  let h : ℝ → ℝ := fun u => ramp (u - b)
  have hl : Continuous l := by unfold l ramp; fun_prop
  have hh : Continuous h := by unfold h ramp; fun_prop
  refine ⟨l, h, a / b, hl, hh, (div_pos ha hb).le, (div_lt_one hb).mpr hab,
    cfc_ne_zero_at hL hl hs (ramp_pos (sub_pos.mpr hsa)),
    cfc_ne_zero_at hL hh ht (ramp_pos (sub_pos.mpr hbt)), ?_⟩
  exact cutoff_estimate ha hab

end TI.Spectral

#print axioms TI.Spectral.spectral_cut
