module

public import HardyExtremal
public import AnalyticClosed

@[expose] public section

/-!
# A compactness criterion for one zero-free vector

The norm bound is uniform as the smaller discs exhaust the unit disc. We use
one ultrafilter for the weak limit in the closed subspace and the boundary
points of minimum modulus on a small circle. A summable majorant for the
Taylor series permits the evaluation points to vary along this filter.
-/

open Filter Topology Metric InnerProductSpace
open scoped ComplexInnerProductSpace

noncomputable section

namespace TI.Hardy

lemma compact_limit {E : Type*} [TopologicalSpace E] (U : Ultrafilter ℕ)
    {s : Set E} (hs : IsCompact s) (u : ℕ → E)
    (hu : ∀ᶠ n in (U : Filter ℕ), u n ∈ s) :
    ∃ x ∈ s, Tendsto u (U : Filter ℕ) (𝓝 x) := by
  obtain ⟨x, hx, hx'⟩ := hs.ultrafilter_le_nhds' (U.map u) (Ultrafilter.mem_map.mpr hu)
  exact ⟨x, hx, by rwa [Ultrafilter.coe_map] at hx'⟩

/-- Weak compactness of a Hilbert ball along a prescribed ultrafilter. -/
lemma weak_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : Ultrafilter ℕ) (u : ℕ → E) {B C : ℝ} {b : ℕ → ℝ}
    (hu : ∀ n, ‖u n‖ ≤ B) (hub : ∀ n, ‖u n‖ ≤ b n)
    (hb : Tendsto b (U : Filter ℕ) (𝓝 C)) :
    ∃ x : E, ‖x‖ ≤ C ∧
      ∀ L : E →L[ℂ] ℂ, Tendsto (fun n => L (u n)) (U : Filter ℕ) (𝓝 (L x)) := by
  let D := toDual ℂ E
  have hcompact := ContinuousLinearMap.isCompact_image_coe_closedBall (0 : E →L[ℂ] ℂ) B
  obtain ⟨_, ⟨f, _, rfl⟩, ht⟩ := compact_limit U hcompact (fun n => ⇑(D (u n))) <|
    Eventually.of_forall fun n =>
      ⟨D (u n), by rw [mem_closedBall, dist_zero_right, D.norm_map]; exact hu n,
        rfl⟩
  let x := D.symm f
  refine ⟨x, ?_, fun L => ?_⟩
  · rw [show ‖x‖ = ‖f‖ from D.symm.norm_map f]
    have hC := ge_of_tendsto hb (Eventually.of_forall fun n => (norm_nonneg _).trans (hub n))
    refine f.opNorm_le_bound hC fun z =>
      le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp ht z).norm (hb.mul_const ‖z‖) ?_
    refine Eventually.of_forall fun n => (D (u n)).le_of_opNorm_le ?_ z
    rw [D.norm_map]
    exact hub n
  · obtain ⟨z, rfl⟩ := D.surjective L
    have h := (tendsto_pi_nhds.mp ht z).conj
    rw [show f z = ⟪x, z⟫ from toDual_symm_apply.symm, inner_conj_symm] at h
    simpa only [D, toDual_apply_apply, inner_conj_symm] using h

variable {σ : ℕ → ℝ} {N : Submodule ℂ H}

lemma coeff_limit (σ : ℕ → ℝ) (hN : IsClosed (N : Set H)) (U : Ultrafilter ℕ)
    {u : ℕ → H} {B C : ℝ} {b : ℕ → ℝ} (hmem : ∀ n, u n ∈ N)
    (hu : ∀ n, ‖u n‖ ≤ B) (hub : ∀ n, ‖u n‖ ≤ b n)
    (hb : Tendsto b (U : Filter ℕ) (𝓝 C)) :
    ∃ x ∈ N, ‖x‖ ≤ C ∧
      (∀ k, Tendsto (fun n => coeff σ (u n) k) (U : Filter ℕ) (𝓝 (coeff σ x k))) ∧
      ∀ L : H →L[ℂ] ℂ, Tendsto (fun n => L (u n)) (U : Filter ℕ) (𝓝 (L x)) := by
  let : CompleteSpace H := @IsClosed.completeSpace_coe _ _ _ (positive : Set (Lp 2)) positive_closed
  let : CompleteSpace N := @IsClosed.completeSpace_coe _ _ _ (N : Set H) hN
  obtain ⟨x, hx, ht⟩ := @weak_limit N _ (Submodule.innerProductSpace N) _ U
    (fun n => (⟨u n, hmem n⟩ : N)) B C b hu hub hb
  refine ⟨x.val, x.property, hx, fun k => ?_, fun L => ht (L ∘L N.subtypeL)⟩
  let L := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k ∘L positive.subtypeL ∘L N.subtypeL
  exact (ht L).div_const (σ k : ℂ)

/-- A bound valid simultaneously at all points of a smaller disc. -/
lemma disc_majorant (hσ : SPlus σ) {C R : ℝ} (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hr : R < 1) :
    Summable (fun k : ℕ => C / σ k * R ^ k) := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hr
  have hlim := (hσ.backward_root.mul_const R).eventually_lt_const
    (by rwa [one_mul] : 1 * R < r)
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (hR.trans hr₁.le) hr₂).mul_left (C / σ 0)) ?_
  filter_upwards [hlim, eventually_ne_atTop (0 : ℕ)] with k hk hk₀
  have hσ₀ := hσ.pos 0
  have hσk := hσ.pos k
  have hratio : σ 0 / σ k ≤ backward σ k := by
    simpa only [Nat.add_zero, backward] using! le_ciSup (hσ.ratios_bounded k).1 0
  have hb : 0 ≤ backward σ k := (div_nonneg hσ₀.le hσk.le).trans hratio
  have hpow : σ 0 / σ k * R ^ k ≤ r ^ k := by
    refine (mul_le_mul_of_nonneg_right hratio (pow_nonneg hR k)).trans ?_
    have h : (backward σ k ^ (k : ℝ)⁻¹ * R) ^ k ≤ r ^ k :=
      pow_le_pow_left₀ (by positivity) hk.le k
    rwa [mul_pow, Real.rpow_inv_natCast_pow hb hk₀] at h
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ C / σ k * R ^ k)]
  calc C / σ k * R ^ k = C / σ 0 * (σ 0 / σ k * R ^ k) := by field_simp
       _ ≤ C / σ 0 * r ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Convergence of bounded coefficient vectors at moving evaluation points. -/
lemma moving_eval (hσ : SPlus σ) {l : Filter ℕ} {u : ℕ → H} {x : H}
    {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C)
    (ht : ∀ k, Tendsto (fun n => coeff σ (u n) k) l (𝓝 (coeff σ x k)))
    {v : ℕ → ℂ} {z : ℂ} (hz : ‖z‖ < 1) (hv : Tendsto v l (𝓝 z)) :
    Tendsto (fun n => eval σ (u n) (v n)) l (𝓝 (eval σ x z)) := by
  obtain ⟨R, hzR, hr⟩ := exists_between hz
  have hC := (norm_nonneg _).trans (hu 0)
  have hR := (norm_nonneg z).trans hzR.le
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n k => coeff σ (u n) k * v n ^ k) (g := fun k => coeff σ x k * z ^ k)
    (disc_majorant hσ hC hR hr) (fun k => (ht k).mul (hv.pow k)) ?_
  filter_upwards [hv.norm.eventually_lt_const hzR] with n hn k
  rw [norm_mul, coeff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hσ.pos k).le, norm_pow]
  have hck : ‖(u n).val k‖ ≤ C := (lp.norm_apply_le_norm (by norm_num) (u n).val k).trans (hu n)
  exact mul_le_mul (div_le_div_of_nonneg_right hck (hσ.pos k).le)
    (pow_le_pow_left₀ (norm_nonneg _) hn.le k) (by positivity) (div_nonneg hC (hσ.pos k).le)

private lemma disk_norm {z w : ℂ} {r : ℝ} (hw : w ∈ closedBall z r) : ‖w‖ ≤ r + ‖z‖ := by
  rw [mem_closedBall, dist_eq_norm] at hw
  exact (norm_le_norm_sub_add w z).trans (add_le_add_left hw _)

/-- An isolated zero would force small values on its surrounding circle.
The circle limit and the vector limit use the same ultrafilter. -/
lemma zeroFreeVector_limit (hσ : SPlus σ) (U : Ultrafilter ℕ)
    {R : ℕ → ℝ} (hRlim : Tendsto R (U : Filter ℕ) (𝓝 1))
    {u : ℕ → H} {B : ℝ} (hu : ∀ n, ‖u n‖ ≤ B) (hu₀ : ∀ n, coeff σ (u n) 0 = 1)
    (hfree : ∀ n, ∀ z : ℂ, ‖z‖ ≤ R n → eval σ (u n) z ≠ 0) {x : H}
    (ht : ∀ k, Tendsto (fun n => coeff σ (u n) k) (U : Filter ℕ) (𝓝 (coeff σ x k))) :
    coeff σ x 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun k => coeff σ x k * z ^ k) v := by
  classical
  have hx₀ := tendsto_nhds_unique (ht 0) (EventuallyEq.tendsto (Eventually.of_forall hu₀))
  refine ⟨hx₀, fun z hz =>
    ⟨eval σ x z, ?_, (Summable.of_norm (coeff_summable hσ x z hz)).hasSum⟩⟩
  obtain ⟨r, hr, hrz, hcircle⟩ :=
    analytic_nonzero_circle (analyticAt_eval hσ x) ((eval_zero σ x).trans hx₀) hz
  have hchoose : ∀ n, ∃ w : ℂ, r + ‖z‖ < R n →
      w ∈ sphere z r ∧ ‖eval σ (u n) w‖ ≤ ‖eval σ (u n) z‖ := by
    intro n
    by_cases hn : r + ‖z‖ < R n
    · obtain ⟨w, hw⟩ := analytic_minimum_on_circle (f := eval σ (u n)) (z := z) hr
        (fun w hw => (analyticAt_eval hσ (u n) w
          ((disk_norm hw).trans_lt hrz)).differentiableAt.differentiableWithinAt)
        (fun w hw => hfree n w ((disk_norm hw).trans hn.le))
      exact ⟨w, fun _ => hw⟩
    · exact ⟨z, fun h' => (hn h').elim⟩
  choose v hv using hchoose
  have hev : ∀ᶠ n in (U : Filter ℕ), r + ‖z‖ < R n :=
    hRlim.eventually_const_lt hrz
  obtain ⟨w, hw, hwlim⟩ := compact_limit U (isCompact_sphere z r) v
    (hev.mono fun n hn => (hv n hn).1)
  have hwd := (disk_norm (sphere_subset_closedBall hw)).trans_lt hrz
  have hle : ‖eval σ x w‖ ≤ ‖eval σ x z‖ := le_of_tendsto_of_tendsto
    (moving_eval hσ hu ht hwd hwlim).norm (moving_eval hσ hu ht hz tendsto_const_nhds).norm
    (hev.mono fun n hn => (hv n hn).2)
  exact norm_pos_iff.mp ((norm_pos_iff.mpr (hcircle w hw)).trans_le hle)

/-- Zero-free approximants on an exhaustion yield a single normalized
zero-free vector in the same closed subspace, with the same norm bound. -/
private lemma zeroFreeVector_of_approx (hσ : SPlus σ) (hN : IsClosed (N : Set H))
    (C : ℝ) (h : ∀ r : ℝ, 0 < r → r < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ x ∈ N, ‖x‖ ≤ C + ε ∧ coeff σ x 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ r → eval σ x z ≠ 0) :
    ∃ x ∈ N, ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun k => coeff σ x k * z ^ k) v := by
  classical
  obtain ⟨R, _, hR, hRlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  choose u huN hub hu₀ hfree using
    fun n => h (R n) (hR n).1 (hR n).2 (1 - R n) (sub_pos.mpr (hR n).2)
  have hu (n) : ‖u n‖ ≤ C + 1 := (hub n).trans <|
    add_le_add_right (sub_le_self 1 (hR n).1.le) _
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hb : Tendsto (fun n => C + (1 - R n)) (U : Filter ℕ) (𝓝 C) := by
    simpa using ((hRlim.const_sub 1).const_add C).mono_left (Ultrafilter.of_le _)
  obtain ⟨x, hxN, hx, ht, _⟩ := coeff_limit σ hN U huN hu hub hb
  exact ⟨x, hxN, hx,
    zeroFreeVector_limit hσ U (hRlim.mono_left (Ultrafilter.of_le _)) hu hu₀ hfree ht⟩

/-- A uniform bound for one normalized vector per smaller disc suffices. -/
theorem zeroFreeVector_of_bounded_discs (hσ : SPlus σ) (hN : IsClosed (N : Set H))
    (C : ℝ) (h : ∀ r : ℝ, 0 < r → r < 1 → ∃ x ∈ N, ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ r → eval σ x z ≠ 0) :
    ∃ x ∈ N, ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun k => coeff σ x k * z ^ k) v := by
  refine zeroFreeVector_of_approx hσ hN C fun r hr hr' ε hε => ?_
  obtain ⟨x, hxN, hx, hx₀, hf⟩ := h r hr hr'
  exact ⟨x, hxN, hx.trans (le_add_of_nonneg_right hε.le), hx₀, hf⟩

/-- In a fixed proper invariant subspace the vector above cannot be cyclic. -/
theorem noncyclic_of_bounded_discs (hσ : SPlus σ) (hN : IsClosed (N : Set H))
    (hne : N ≠ ⊤) {Z : H →L[ℂ] H} (_hZ : IsZ σ Z) (hi : ∀ x ∈ N, Z x ∈ N)
    (C : ℝ) (h : ∀ r : ℝ, 0 < r → r < 1 → ∃ x ∈ N, ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ r → eval σ x z ≠ 0) :
    ∃ x ∈ N, ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun k => coeff σ x k * z ^ k) v) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) x)).topologicalClosure ≠ ⊤ := by
  obtain ⟨x, hxN, hx, hx₀, hfree⟩ := zeroFreeVector_of_bounded_discs hσ hN C h
  exact ⟨x, hxN, hx, hx₀, hfree, noncyclic_of_mem hN hne hi hxN⟩

variable {Z : H →L[ℂ] H}

/-- Division at one point can preserve every point where the original
function is nonzero. Otherwise division would give infinite order there. -/
private lemma clear_one (hσ : SPlus σ) (hZ : IsZ σ Z) (hd : Division σ Z N)
    {x : H} (hx : x ∈ N) (hx₀ : coeff σ x 0 ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ y ∈ N, (∀ w : ℂ, ‖w‖ < 1 → eval σ x w ≠ 0 → eval σ y w ≠ 0) ∧ eval σ y z ≠ 0 := by
  by_contra! h
  have hz' : z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have hord : ∀ n : ℕ, ∀ y ∈ N,
      (∀ w : ℂ, ‖w‖ < 1 → eval σ x w ≠ 0 → eval σ y w ≠ 0) →
      (n : ℕ∞) ≤ analyticOrderAt (eval σ y) z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy hy'
      obtain ⟨u, hu, he⟩ := hd z hz y hy (h y hy hy')
      have hp (w : ℂ) (hw : ‖w‖ < 1) (hwx : eval σ x w ≠ 0) : eval σ u w ≠ 0 := by
        intro hw₀
        apply hy' w hw hwx
        rw [← he, eval_z_sub_smul hσ hZ u z w hw, hw₀, mul_zero]
      have hg : eval σ y =ᶠ[𝓝 z] ((· - z) * eval σ u) := by
        filter_upwards [isOpen_ball.mem_nhds hz'] with w hw
        rw [← he, Pi.mul_apply]
        exact eval_z_sub_smul hσ hZ u z w (by simpa using hw)
      rw [analyticOrderAt_congr hg, analyticOrderAt_mul (by fun_prop) (analyticAt_eval hσ u z hz),
        analyticOrderAt_id_sub_const_self, Nat.cast_succ, add_comm]
      exact add_le_add_right (ih u hu hp) _
  have ha : AnalyticOnNhd ℂ (eval σ x) (ball 0 1) :=
    fun w hw => analyticAt_eval hσ x w (by simpa using hw)
  have h₀ : analyticOrderAt (eval σ x) 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (by rwa [eval_zero]))
  exact ha.analyticOrderAt_ne_top_of_isPreconnected (convex_ball _ _).isPreconnected
    (mem_ball_self one_pos) hz' (by simp [h₀])
    (ENat.eq_top_iff_forall_ge.mpr fun n => hord n x hx fun _ _ h' => h')

private lemma clear_finite (hσ : SPlus σ) (hZ : IsZ σ Z) (hd : Division σ Z N)
    {x : H} (hx : x ∈ N) (hx₀ : coeff σ x 0 ≠ 0) {s : Set ℂ} (hs : s.Finite)
    (hsub : s ⊆ ball 0 1) :
    ∃ y ∈ N, (∀ w : ℂ, ‖w‖ < 1 → eval σ x w ≠ 0 → eval σ y w ≠ 0) ∧
      ∀ w ∈ s, eval σ y w ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨x, hx, fun _ _ h => h, by simp⟩
  | @insert z s _ _ ih =>
    obtain ⟨hz, hs⟩ := Set.insert_subset_iff.mp hsub
    obtain ⟨y, hy, hxy, hys⟩ := ih hs
    have hy₀ : coeff σ y 0 ≠ 0 := by
      rw [← eval_zero]
      exact hxy 0 (by simp) (by rwa [eval_zero])
    obtain ⟨u, hu, hyu, huz⟩ := clear_one hσ hZ hd hy hy₀ (by simpa using hz : ‖z‖ < 1)
    refine ⟨u, hu, fun w hw h' => hyu w hw (hxy w hw h'), fun w hw => ?_⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hws
    · exact huz
    · exact hyu w (by simpa using hs hws) (hys w hws)

/-- In every nonzero subspace with division, the smaller-disc minimization
problem has an admissible vector. Closedness and invariance are unnecessary. -/
theorem exists_zeroFree_disc (hσ : SPlus σ) (hZ : IsZ σ Z) (hn : N ≠ ⊥)
    (hd : Division σ Z N) {r : ℝ} (hr : r < 1) :
    ∃ y ∈ N, coeff σ y 0 = 1 ∧ ∀ w : ℂ, ‖w‖ ≤ r → eval σ y w ≠ 0 := by
  obtain ⟨x, hx, hx₀⟩ := exists_coeff_zero_ne hσ hZ hn hd
  have ha : AnalyticOnNhd ℂ (eval σ x) (ball 0 1) :=
    fun w hw => analyticAt_eval hσ x w (by simpa using hw)
  have he : ∀ᶠ w in codiscreteWithin (ball (0 : ℂ) 1), eval σ x w ≠ 0 := by
    refine (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball _ _).isPreconnected).resolve_left fun h => hx₀ ?_
    rw [← eval_zero]
    exact h (mem_ball_self one_pos)
  have hi : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hs : (closedBall (0 : ℂ) r \ {w | eval σ x w ≠ 0}).Finite :=
    (isCompact_closedBall 0 r).finite_sdiff_of_mem_codiscreteWithin
      (he.filter_mono (codiscreteWithin_mono hi))
  obtain ⟨y, hy, hxy, hys⟩ := clear_finite hσ hZ hd hx hx₀ hs (Set.sdiff_subset.trans hi)
  have hy₀ : coeff σ y 0 ≠ 0 := by
    rw [← eval_zero]
    exact hxy 0 (by simp) (by rwa [eval_zero])
  let c := (coeff σ y 0)⁻¹
  have hc (n : ℕ) : coeff σ (c • y) n = c * coeff σ y n := mul_div_assoc _ _ _
  refine ⟨c • y, N.smul_mem _ hy, (hc 0).trans (inv_mul_cancel₀ hy₀), fun w hw => ?_⟩
  have hyw : eval σ y w ≠ 0 := by
    by_cases hwx : eval σ x w ≠ 0
    · exact hxy w (hw.trans_lt hr) hwx
    · exact hys w ⟨by simpa using hw, hwx⟩
  have hval : eval σ (c • y) w = c * eval σ y w := by
    unfold eval
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [hc, mul_assoc]
  rw [hval]
  exact mul_ne_zero (inv_ne_zero hy₀) hyw

/-- Cost of avoiding zeros on a closed disc while fixing the constant
coefficient. The criterion below proves the defining set is nonempty. -/
def discCost (σ : ℕ → ℝ) (N : Submodule ℂ H) (r : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ y ∈ N, coeff σ y 0 = 1 ∧
    (∀ w : ℂ, ‖w‖ ≤ r → eval σ y w ≠ 0) ∧ ‖y‖ = t}

/-- The uniform bound holds exactly when a single normalized vector avoids
all zeros in the open disc with that bound. The proof uses approximate
minimizers for the individual discs. -/
theorem discCost_le_iff (hσ : SPlus σ) (hZ : IsZ σ Z) (hN : IsClosed (N : Set H))
    (hn : N ≠ ⊥) (hd : Division σ Z N) (C : ℝ) :
    (∀ r : ℝ, 0 < r → r < 1 → discCost σ N r ≤ C) ↔
      ∃ x ∈ N, ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧
        ∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun k => coeff σ x k * z ^ k) v := by
  constructor
  · intro h
    refine zeroFreeVector_of_approx hσ hN C fun r hr hr' ε hε => ?_
    obtain ⟨x, hx, hx₀, hxf⟩ := exists_zeroFree_disc hσ hZ hn hd hr'
    have hlt : discCost σ N r < C + ε := (h r hr hr').trans_lt (lt_add_of_pos_right C hε)
    unfold discCost at hlt
    obtain ⟨_, ⟨y, hy, hy₀, hyf, rfl⟩, hy'⟩ :=
      exists_lt_of_csInf_lt (by exact ⟨‖x‖, x, hx, hx₀, hxf, rfl⟩) hlt
    exact ⟨y, hy, hy'.le, hy₀, hyf⟩
  · rintro ⟨x, hxN, hx, hx₀, hf⟩ r _ hr
    unfold discCost
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨x, hxN, hx₀, ?_, rfl⟩) hx
    · rintro _ ⟨y, _, _, _, rfl⟩
      exact norm_nonneg _
    · intro w hw
      obtain ⟨v, hv, hsum⟩ := hf w (hw.trans_lt hr)
      rwa [eval, hsum.tsum_eq]

/-- In finite approximations it suffices to make the first finitely many
pairings small, with a fixed nonzero functional and a fixed norm bound. -/
theorem noncyclic_of_finite_tests (hσ : SPlus σ) (_hZ : IsZ σ Z)
    (L : H →L[ℂ] ℂ) (hL : L ≠ 0) (C : ℝ)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ x : H, ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧ (∀ z : ℂ, ‖z‖ ≤ r → eval σ x z ≠ 0) ∧
        ∀ n : ℕ, n ≤ m → ‖L ((Z ^ n) x)‖ ≤ ε) :
    ∃ x : H, (∀ n : ℕ, L ((Z ^ n) x) = 0) ∧ ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun k => coeff σ x k * z ^ k) v) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) x)).topologicalClosure ≠ ⊤ := by
  classical
  obtain ⟨R, _, hR, hRlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  choose u hu hu₀ hfree htest using
    fun n => h (R n) (hR n).1 (hR n).2 n (1 - R n) (sub_pos.mpr (hR n).2)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hRt : Tendsto R (U : Filter ℕ) (𝓝 1) := hRlim.mono_left (Ultrafilter.of_le _)
  have htop : IsClosed ((⊤ : Submodule ℂ H) : Set H) := isClosed_univ
  obtain ⟨x, _, hx, ht, hweak⟩ := coeff_limit σ htop U (fun _ => Submodule.mem_top)
    hu hu (tendsto_const_nhds (x := C))
  obtain ⟨hx₀, hxf⟩ := zeroFreeVector_limit hσ U hRt hu hu₀ hfree ht
  have hzero (n : ℕ) : L ((Z ^ n) x) = 0 := by
    have hle : ‖L ((Z ^ n) x)‖ ≤ 1 - 1 := by
      refine le_of_tendsto_of_tendsto (hweak (L ∘L Z ^ n)).norm (hRt.const_sub 1) ?_
      filter_upwards [(eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)] with m hm
      exact htest m n hm
    rwa [sub_self, norm_le_zero_iff] at hle
  refine ⟨x, hzero, hx, hx₀, hxf, ?_⟩
  have hsub : (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) x)).topologicalClosure ≤
      LinearMap.ker L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro _ ⟨n, rfl⟩
    exact hzero n
  intro he
  rw [he] at hsub
  apply hL
  apply ContinuousLinearMap.ext
  intro y
  exact hsub (Submodule.mem_top (x := y))

/-- A common nonzero functional provides the fixed subspace even when
the approximating vectors are found by different constructions. -/
theorem noncyclic_of_common_functional (hσ : SPlus σ) (hZ : IsZ σ Z)
    (L : H →L[ℂ] ℂ) (hL : L ≠ 0) (C : ℝ)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∃ x : H, ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ r → eval σ x z ≠ 0) ∧ ∀ n : ℕ, L ((Z ^ n) x) = 0) :
    ∃ x : H, (∀ n : ℕ, L ((Z ^ n) x) = 0) ∧ ‖x‖ ≤ C ∧ coeff σ x 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun k => coeff σ x k * z ^ k) v) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) x)).topologicalClosure ≠ ⊤ := by
  refine noncyclic_of_finite_tests hσ hZ L hL C fun r hr hr' _ ε hε => ?_
  obtain ⟨x, hx, hx₀, hf, hxL⟩ := h r hr hr'
  exact ⟨x, hx, hx₀, hf, fun n _ => by rw [hxL n, norm_zero]; exact hε.le⟩

end TI.Hardy

#print axioms TI.Hardy.zeroFreeVector_of_bounded_discs
#print axioms TI.Hardy.noncyclic_of_bounded_discs
#print axioms TI.Hardy.exists_zeroFree_disc
#print axioms TI.Hardy.discCost_le_iff
#print axioms TI.Hardy.noncyclic_of_finite_tests
#print axioms TI.Hardy.noncyclic_of_common_functional

#print axioms TI.Hardy.compact_limit
#print axioms TI.Hardy.weak_limit
#print axioms TI.Hardy.coeff_limit
#print axioms TI.Hardy.moving_eval
#print axioms TI.Hardy.disc_majorant
#print axioms TI.Hardy.zeroFreeVector_limit
