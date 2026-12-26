module

public import ShiftGrowth
public import PositiveMeans

@[expose] public section

/-!
# Operator weights with a nonscalar asymptotic growth operator

The first two criteria use only forward products on one fibre. The third
uses commuting weights on the forward half-axis. The last theorem reads
the matrix of Hamid and Pearcy in their original direction of shift.
-/

open Filter Topology
open scoped ENNReal
noncomputable section

namespace TI
open Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma two_spectral_points {L : H →L[ℂ] H} (hL : IsSelfAdjoint L)
    (h : ∀ t : ℝ, L ≠ algebraMap ℝ (H →L[ℂ] H) t) :
    ∃ a b : ℝ, a ∈ spectrum ℝ L ∧ b ∈ spectrum ℝ L ∧ a < b := by
  obtain ⟨s, hs⟩ := spectrum.nonempty L
  have ha : s.re ∈ spectrum ℝ L := hL.spectrumRestricts.apply_mem hs
  by_contra hn
  apply h s.re
  rw [← cfc_const s.re L hL]
  exact (cfc_id ℝ L hL).symm.trans (cfc_congr fun x hx =>
    le_antisymm (le_of_not_gt fun hlt => hn ⟨_, _, ha, hx, hlt⟩)
      (le_of_not_gt fun hlt => hn ⟨_, _, hx, ha, hlt⟩))

/-- Strong convergence of the positive roots on one fibre along any sequence
of times tending to infinity suffices. No inverses or commutation are required. -/
theorem root_subsequence_hyperinvariant
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (L : H →L[ℂ] H)
    (ht : ∀ x, Tendsto (fun j => ((star (W (k j)) * W (k j)) ^
      ((2 * (k j : ℝ))⁻¹) : H →L[ℂ] H) x) atTop (𝓝 (L x)))
    (hL : ∀ t : ℝ, L ≠ algebraMap ℝ (H →L[ℂ] H) t) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => H) p),
      IsClosed (M : Set (lp (fun _ : ℤ => H) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  let R := fun j => canonicalRoot (W (k j)) (k j)
  have hR : ∀ j, 0 ≤ R j := fun j => canonicalRoot_nonneg _ _
  have he (j : ℕ) : R j ^ (2 * k j) = star (W (k j)) * W (k j) := by
    rcases (k j).eq_zero_or_pos with he | he
    · rw [he, hw, mul_zero, pow_zero, star_one, one_mul]
    exact canonicalRoot_pow _ _ he
  obtain ⟨M, hc, hb, hm, hi⟩ := root_power_invariant A T hT W hw hs R k hk hR he L ht
    (two_spectral_points (.of_nonneg (strong_nonneg hR ht)) hL)
  exact ⟨M, hc, hb, hm, fun B hB => hi B (powerBound_of_commutes k hB)⟩

/-- The logarithmic formulation. Invertibility is imposed only on the
sampled products and no uniform bound on the inverses is used. -/
theorem log_subsequence_hyperinvariant
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (W : ℕ → H →L[ℂ] H) (hw : W 0 = 1) (hs : ∀ n, W (n + 1) = A n * W n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hu : ∀ j, IsUnit (W (k j)))
    (L : H →L[ℂ] H) (hsa : IsSelfAdjoint L)
    (ht : ∀ x, Tendsto (fun j => ((k j : ℝ)⁻¹ • CFC.log (CFC.abs (W (k j)))) x)
      atTop (𝓝 (L x)))
    (hL : ∀ t : ℝ, L ≠ algebraMap ℝ (H →L[ℂ] H) t) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => H) p),
      IsClosed (M : Set (lp (fun _ : ℤ => H) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  apply root_subsequence_hyperinvariant A T hT W hw hs k hk (cfc Real.exp L)
  · intro x
    refine (tendsto_cfc_strong (A := fun j => growthLog (W (k j)) (k j))
      (fun _ => growthLog_sa _ _) hsa ht Real.continuous_exp x).congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with j hj
    rw [exp_growthLog _ _ (hu j) hj]
    rfl
  · intro t he
    apply hL (Real.log t)
    have hh := CFC.log_exp L hsa
    rw [← CFC.real_exp_eq_normedSpace_exp hsa, he, CFC.log_algebraMap] at hh
    exact hh.symm

/-- Pairwise commutation, a uniform positive lower bound and a nonscalar
strong limit are sufficient on the forward half-axis alone. -/
theorem commuting_positive_hyperinvariant
    (A : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p)
    (hT : ∀ x (n : ℤ), T x (n + 1) = A n (x n))
    (θ : ℝ) (hθ : 0 < θ) (hb : ∀ n : ℕ, algebraMap ℝ (H →L[ℂ] H) θ ≤ A n)
    (hc : ∀ m n : ℕ, Commute (A m) (A n)) (P : H →L[ℂ] H)
    (ht : ∀ x, Tendsto (fun n : ℕ => A n x) atTop (𝓝 (P x)))
    (hP : ∃ a b : ℝ, a ∈ spectrum ℝ P ∧ b ∈ spectrum ℝ P ∧ a < b) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => H) p),
      IsClosed (M : Set (lp (fun _ : ℤ => H) p)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => H) p →L[ℂ] lp (fun _ : ℤ => H) p,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  let W : ℕ → H →L[ℂ] H := Nat.rec 1 fun n V => A n * V
  have hw : W 0 = 1 := rfl
  have hs (n : ℕ) : W (n + 1) = A n * W n := rfl
  obtain ⟨R, hR, he, hr⟩ := positive_means (fun n => A n) W P θ hθ hb hc ht hw hs
  obtain ⟨M, hm, h0, h1, hi⟩ :=
    root_power_invariant A T hT W hw hs R id tendsto_id hR he P hr hP
  exact ⟨M, hm, h0, h1, fun B hB => hi B (powerBound_of_commutes id hB)⟩

/-- Transport hyperinvariance through mutually inverse intertwining maps. -/
theorem hyperinvariant_of_intertwining {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] E) (S : F →L[ℂ] F) (J : E →L[ℂ] F) (D : F →L[ℂ] E)
    (hd : ∀ x, D (J x) = x) (hj : ∀ x, J (D x) = x)
    (h : ∀ x, J (T x) = S (J x)) (hs : HasNHS S) : HasNHS T := by
  obtain ⟨M, hc, hb, hp, hi⟩ := hs
  let N := M.comap J.toLinearMap
  have hm (x) : x ∈ N ↔ J x ∈ M := Iff.rfl
  refine ⟨N, hc.preimage J.continuous, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, hy0⟩ := M.ne_bot_iff.mp hb
    refine N.ne_bot_iff.mpr ⟨D y, (hm _).mpr (by rwa [hj]), ?_⟩
    intro h0
    apply hy0
    rw [← hj y, h0, map_zero]
  · intro he
    apply hp
    rw [eq_top_iff]
    intro y _
    have hy : D y ∈ N := by rw [he]; exact Submodule.mem_top
    simpa only [hj] using (hm _).mp hy
  · intro B hB x hx
    have hD (y : F) : D (S y) = T (D y) := by
      have ht := h (D y)
      rw [hj] at ht
      rw [← ht, hd]
    have hc' : (J ∘L B ∘L D) ∘L S = S ∘L (J ∘L B ∘L D) := by
      apply ContinuousLinearMap.ext
      intro y
      change J (B (D (S y))) = S (J (B (D y)))
      rw [hD, comm_apply hB, h]
    apply (hm _).mpr
    have ht := hi _ hc' _ ((hm _).mp hx)
    change J (B (D (J x))) ∈ M at ht
    rwa [hd] at ht

/-- The original two central identity blocks and reflection in the zero
fibre give a family ordered by the spectrum of the negative tail limit. -/
theorem hamid_pearcy_family
    (P : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2)
    (hT : ∀ x (j : ℤ), T x (j - 1) =
      (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℝ (P n) ⊆ Set.Icc θ 1)
    (hc : ∀ m n, Commute (P m) (P n))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (L x))) :
    ∃ M : ℝ → Submodule ℂ (lp (fun _ : ℤ => H) 2), Monotone M ∧
      (∀ s, IsClosed (M s : Set (lp (fun _ : ℤ => H) 2))) ∧
      (∀ s (C : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2),
        C ∘L T = T ∘L C → ∀ x ∈ M s, C x ∈ M s) ∧
      ∀ s t c : ℝ, s < c → c < t → c ∈ spectrum ℝ L → M s < M t := by
  let X := lp (fun _ : ℤ => H) 2
  let J : X →L[ℂ] X := LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (-n), memℓp_comp_equiv (Equiv.neg ℤ) x.memℓp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => by
        rw [one_mul]
        exact (norm_comp_equiv (Equiv.neg ℤ) x _ fun _ => rfl).le)
  have hj (x : X) (n : ℤ) : J x n = x (-n) := rfl
  have hjj (x : X) : J (J x) = x := by
    apply lp.ext
    funext n
    rw [hj, hj, neg_neg]
  let A : ℤ → H →L[ℂ] H := fun n =>
    if -n < 0 then P (-n) else if -n ≤ 1 then 1 else P (-n - 1)
  let S := J ∘L T ∘L J
  have hs (x : X) (n : ℤ) : S x (n+1) = A n (x n) := by
    change J (T (J x)) (n+1) = _
    rw [hj, show -(n+1) = -n - 1 by ring, hT, hj, neg_neg]
  have ha (n : ℕ) : A n = if n = 0 then 1 else P (-(n : ℤ)) := by
    unfold A
    split_ifs <;> first | rfl | omega
  have hbA (n : ℕ) : algebraMap ℝ (H →L[ℂ] H) θ ≤ A n := by
    rw [ha]
    split
    · simpa using algebraMap_mono (H →L[ℂ] H) hθ1.le
    · exact (algebraMap_le_iff_le_spectrum (IsSelfAdjoint.of_nonneg (hp _))).mpr
        fun t h => (hb _ h).1
  have hcA (m n : ℕ) : Commute (A m) (A n) := by
    rw [ha, ha]
    by_cases hm : m = 0
    · rw [ite_eq_left hm]
      exact Commute.one_left _
    rw [ite_eq_right hm]
    by_cases hn : n = 0
    · rw [ite_eq_left hn]
      exact Commute.one_right _
    rw [ite_eq_right hn]
    exact hc _ _
  have htA (x : H) : Tendsto (fun n : ℕ => A n x) atTop (𝓝 (L x)) := by
    refine (ht x).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    rw [ha, ite_eq_right hn]
  let W : ℕ → H →L[ℂ] H := Nat.rec 1 fun n V => A n * V
  have hw : W 0 = 1 := rfl
  have hw' (n : ℕ) : W (n + 1) = A n * W n := rfl
  obtain ⟨R, hR, he, hr⟩ :=
    positive_means (fun n => A n) W L θ hθ hbA hcA htA hw hw'
  obtain ⟨M, hm, hcl, hi, hlt⟩ :=
    root_power_chain A S hs W hw hw' R id tendsto_id hR he L hr
  let N (s : ℝ) := (M s).comap J.toLinearMap
  have hN (s : ℝ) (x : X) : x ∈ N s ↔ J x ∈ M s := Iff.rfl
  have hmono : Monotone N := fun _ _ h _ hx => hm h ((hN _ _).mp hx)
  refine ⟨N, hmono, fun s => (hcl s).preimage J.continuous, ?_, ?_⟩
  · intro s C hC x hx
    have hcomm : (J ∘L C ∘L J) ∘L S = S ∘L (J ∘L C ∘L J) := by
      apply ContinuousLinearMap.ext
      intro y
      change J (C (J (J (T (J y))))) = J (T (J (J (C (J y)))))
      rw [hjj, hjj, comm_apply hC]
    have hv := hi s _ (powerBound_of_commutes id hcomm) (J x) ((hN _ _).mp hx)
    change J (C (J (J x))) ∈ M s at hv
    rw [hjj] at hv
    exact hv
  · intro s t c hsc hct hmem
    refine lt_of_le_not_ge (hmono (hsc.trans hct).le) ?_
    intro hn
    apply (hlt s t c hsc hct hmem).not_ge
    intro y hy
    have hv : J y ∈ N t := (hN _ _).mpr (by rwa [hjj])
    simpa only [hjj] using (hN _ _).mp (hn hv)

/-- For the full interval in Definition 2.1 there is a strictly increasing
continuum of nonzero proper closed hyperinvariant subspaces. -/
theorem hamid_pearcy_chain
    (P : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2)
    (hT : ∀ x (j : ℤ), T x (j - 1) =
      (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℝ (P n) ⊆ Set.Icc θ 1)
    (hc : ∀ m n, Commute (P m) (P n))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (L x)))
    (hL : Set.Icc θ 1 ⊆ spectrum ℝ L) :
    ∃ M : ℝ → Submodule ℂ (lp (fun _ : ℤ => H) 2), StrictMonoOn M (Set.Ioo θ 1) ∧
      ∀ r ∈ Set.Ioo θ 1, IsClosed (M r : Set (lp (fun _ : ℤ => H) 2)) ∧
        M r ≠ ⊥ ∧ M r ≠ ⊤ ∧
        ∀ C : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2,
          C ∘L T = T ∘L C → ∀ x ∈ M r, C x ∈ M r := by
  obtain ⟨M, _, hcl, hi, hlt⟩ := hamid_pearcy_family P T hT θ hθ hθ1 hp hb hc L ht
  refine ⟨M, ?_, fun r hr => ⟨hcl r, ?_, ?_, hi r⟩⟩
  · intro s hs t ht' hst
    obtain ⟨c, hsc, hct⟩ := exists_between hst
    exact hlt s t c hsc hct (hL ⟨(hs.1.trans hsc).le, (hct.trans ht'.2).le⟩)
  · exact (hlt (θ - 1) r θ (sub_lt_self _ one_pos) hr.1 (hL ⟨le_rfl, hθ1.le⟩)).ne_bot
  · exact (hlt r (1 + 1) 1 hr.2 (lt_add_one _) (hL ⟨hθ1.le, le_rfl⟩)).ne_top

/-- The left-moving matrix in Hamid--Pearcy, Definitions 2.1--2.2.
The spectral endpoints of the negative tail limit suffice. -/
theorem hamid_pearcy_problem_4_4
    (P : ℤ → H →L[ℂ] H) (T : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2)
    (hT : ∀ x (j : ℤ), T x (j - 1) =
      (if j < 0 then P j else if j ≤ 1 then 1 else P (j - 1)) (x j))
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hp : ∀ n, 0 ≤ P n) (hb : ∀ n, spectrum ℝ (P n) ⊆ Set.Icc θ 1)
    (hc : ∀ m n, Commute (P m) (P n))
    (L : H →L[ℂ] H) (ht : ∀ x, Tendsto (fun n : ℕ => P (-(n : ℤ)) x) atTop (𝓝 (L x)))
    (hl : θ ∈ spectrum ℝ L) (hu : 1 ∈ spectrum ℝ L) :
    ∃ M : Submodule ℂ (lp (fun _ : ℤ => H) 2),
      IsClosed (M : Set (lp (fun _ : ℤ => H) 2)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ B : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2,
        B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M := by
  obtain ⟨M, _, hcl, hi, hlt⟩ := hamid_pearcy_family P T hT θ hθ hθ1 hp hb hc L ht
  obtain ⟨r, hr, hr'⟩ := exists_between hθ1
  exact ⟨M r, hcl r, (hlt (θ - 1) r θ (sub_lt_self _ one_pos) hr hl).ne_bot,
    (hlt r (1 + 1) 1 hr' (lt_add_one _) hu).ne_top, hi r⟩

end TI
#print axioms TI.root_subsequence_hyperinvariant
#print axioms TI.log_subsequence_hyperinvariant
#print axioms TI.commuting_positive_hyperinvariant
#print axioms TI.hamid_pearcy_chain
#print axioms TI.hamid_pearcy_problem_4_4
