module

public import Hardy

@[expose] public section

/-!
# Division in a one-sided invariant subspace

For a nonzero space closed under division by each linear factor at a zero,
all functions cannot vanish at the same point. The coefficient of degree zero
then identifies the quotient by the forward shift with the scalar field.
-/

open Filter Topology
noncomputable section

namespace TI.Hardy

/-- Division by `w - z` within the subspace whenever the function vanishes at `z`. -/
def Division (σ : ℕ → ℝ) (Z : H →L[ℂ] H) (N : Submodule ℂ H) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → ∀ x ∈ N, eval σ x z = 0 → ∃ y ∈ N, Z y - z • y = x

@[simp] lemma eval_zero (σ : ℕ → ℝ) (x : H) : eval σ x 0 = coeff σ x 0 := by
  unfold eval
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

variable {σ : ℕ → ℝ} {Z : H →L[ℂ] H} {N : Submodule ℂ H}

/-- Division at the origin suffices to show that the constant term is nonzero
for at least one element. Otherwise every coefficient vanishes on the subspace. -/
lemma exists_coeff_zero_ne (hσ : SPlus σ) (hZ : IsZ σ Z)
    (hN : N ≠ ⊥) (hd : Division σ Z N) : ∃ x ∈ N, coeff σ x 0 ≠ 0 := by
  by_contra! h
  have hz : ∀ n : ℕ, ∀ x ∈ N, coeff σ x n = 0 := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hd 0 (by simp) x hx (by rw [eval_zero, h x hx])
      rw [zero_smul, sub_zero] at hxy
      rw [← hxy, (hZ y).2 n, ih y hy]
  apply hN
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply lp.ext
  funext k
  change x.val k = 0
  rcases lt_or_ge k 0 with hk | hk
  · exact (mem_positive _).mp x.property k hk
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hn : (σ n : ℂ) ≠ 0 := by exact_mod_cast (hσ.pos n).ne'
  exact (div_eq_zero_iff.mp (hz n x hx)).resolve_right hn

/-- The coefficient identity for division also holds on the open disc. -/
lemma eval_z_sub_smul (hσ : SPlus σ) (hZ : IsZ σ Z) (y : H) (z t : ℂ) (ht : ‖t‖ < 1) :
    eval σ (Z y - z • y) t = (t - z) * eval σ y t := by
  rw [sub_mul, ← z_evaluation hσ hZ y t ht]
  have h₁ := (Summable.of_norm (coeff_summable hσ (Z y) t ht)).hasSum
  have h₂ := (Summable.of_norm (coeff_summable hσ y t ht)).hasSum
  unfold eval
  refine ((h₁.sub (h₂.mul_left z)).congr_fun ?_).tsum_eq
  intro n
  change ((Z y).val n - z * y.val n) / (σ n : ℂ) * t ^ n =
    (Z y).val n / (σ n : ℂ) * t ^ n - z * (y.val n / (σ n : ℂ) * t ^ n)
  ring

/-- Repeated division forces infinite order at a common zero. Analyticity on
the disc then contradicts the existence of a nonzero constant term. -/
theorem zeroFree_of_division (hσ : SPlus σ) (hZ : IsZ σ Z)
    (hN : N ≠ ⊥) (hd : Division σ Z N) : ZeroFree σ N := by
  intro z hz
  suffices ∃ x ∈ N, eval σ x z ≠ 0 by
    obtain ⟨x, hx, hv⟩ := this
    exact ⟨x, hx, eval σ x z, hv, (Summable.of_norm (coeff_summable hσ x z hz)).hasSum⟩
  by_contra! h
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hord : ∀ n : ℕ, ∀ x ∈ N, (n : ℕ∞) ≤ analyticOrderAt (eval σ x) z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hd z hz x hx (h x hx)
      have hg : eval σ x =ᶠ[𝓝 z] ((· - z) * eval σ y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with t ht
        rw [← hxy, Pi.mul_apply]
        exact eval_z_sub_smul hσ hZ y z t (by simpa using ht)
      rw [analyticOrderAt_congr hg, analyticOrderAt_mul (by fun_prop) (analyticAt_eval hσ y z hz),
        analyticOrderAt_id_sub_const_self, Nat.cast_succ, add_comm]
      exact add_le_add_right (ih y hy) _
  obtain ⟨x, hx, hx₀⟩ := exists_coeff_zero_ne hσ hZ hN hd
  have ha : AnalyticOnNhd ℂ (eval σ x) (Metric.ball 0 1) :=
    fun t ht => analyticAt_eval hσ x t (by simpa using ht)
  have h₀ : analyticOrderAt (eval σ x) 0 = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (by rwa [eval_zero]))
  exact ha.analyticOrderAt_ne_top_of_isPreconnected (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self one_pos) hz' (by simp [h₀])
    (ENat.eq_top_iff_forall_ge.mpr fun n => hord n x hx)

/-- Evaluation at zero induces an isomorphism `N / zN ≃ ℂ`. -/
theorem index_one_of_division (hσ : SPlus σ) (hZ : IsZ σ Z) (hN : N ≠ ⊥)
    (hi : ∀ x ∈ N, Z x ∈ N) (hd : Division σ Z N) :
    Module.rank ℂ (N ⧸ zRange Z N hi) = 1 := by
  let φ : N →ₗ[ℂ] ℂ :=
    { toFun := fun x => coeff σ x.val 0
      map_add' := fun x y => add_div _ _ _
      map_smul' := fun c x => mul_div_assoc _ _ _ }
  have hker : LinearMap.ker φ = zRange Z N hi := by
    ext x
    rw [LinearMap.mem_ker, zRange, LinearMap.mem_range]
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := hd 0 (by simp) x.val x.property (by rw [eval_zero]; exact hx)
      rw [zero_smul, sub_zero] at hxy
      exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
    · rintro ⟨y, rfl⟩
      exact (hZ y.val).1
  have hsurj : Function.Surjective φ := by
    obtain ⟨x, hx, hx₀⟩ := exists_coeff_zero_ne hσ hZ hN hd
    intro c
    refine ⟨(c / coeff σ x 0) • (⟨x, hx⟩ : N), ?_⟩
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ c hx₀
  rw [← hker, (φ.quotKerEquivOfSurjective hsurj).rank_eq, CommSemiring.rank_self]

/-- The division property implies the zero-free index-one conclusion of Corollary 6. -/
theorem zeroFree_index_of_division (hσ : SPlus σ) (hZ : IsZ σ Z)
    (hN : N ≠ ⊥) (hi : ∀ x ∈ N, Z x ∈ N) (hd : Division σ Z N) :
    ZeroFree σ N ∧ Module.rank ℂ (N ⧸ zRange Z N hi) = 1 :=
  ⟨zeroFree_of_division hσ hZ hN hd, index_one_of_division hσ hZ hN hi hd⟩

/-- The function on the open unit disc uniquely determines its weighted coefficient vector. -/
theorem eval_ext {σ : ℕ → ℝ} (hσ : SPlus σ) {x y : H}
    (h : ∀ z : ℂ, ‖z‖ < 1 → eval σ x z = eval σ y z) : x = y := by
  have hs (u : H) : HasFPowerSeriesAt (eval σ u)
      (FormalMultilinearSeries.ofScalars ℂ (coeff σ u)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [zero_add]
    refine (Summable.of_norm (coeff_summable hσ u z (by simpa using hz))).hasSum.congr_fun
      fun n => ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  have he := (hs x).eq_formalMultilinearSeries_of_eventually (hs y)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos)
      (fun z hz => h z (by simpa using hz)))
  have hc := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ he
  apply Subtype.ext
  apply lp.ext
  funext k
  rcases lt_or_ge k 0 with hk | hk
  · exact ((mem_positive _).mp x.property k hk).trans ((mem_positive _).mp y.property k hk).symm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hn : (σ n : ℂ) ≠ 0 := by exact_mod_cast (hσ.pos n).ne'
  exact (div_left_inj₀ hn).mp (congrFun hc n)

end TI.Hardy

end

#print axioms TI.Hardy.eval_ext
