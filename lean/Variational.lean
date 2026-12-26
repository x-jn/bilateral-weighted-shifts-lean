module

public import Mathlib

@[expose] public section

/-!
# A variational principle for distances

Starting in a closed subset of a complete metric space, take descending steps
whose length is paid for by the decrease in distance to a fixed target. Each
step recovers at least half of the largest possible decrease under this rule.
-/

open Filter Topology
noncomputable section
namespace TI

/-- Take a step which achieves at least half of every available improvement. -/
private lemma variational_step {X : Type*} (d : X → ℝ) (hd : ∀ x, 0 ≤ d x)
    (R : X → X → Prop) (hr : ∀ x, R x x) (x : X) :
    ∃ y, R x y ∧ ∀ z, R x z → 2 * d y ≤ d x + d z := by
  let S := d '' {z | R x z}
  have hS : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact hd z
  have hl (z) (hz : R x z) : sInf S ≤ d z := csInf_le hS ⟨z, hz, rfl⟩
  rcases le_or_gt (d x) (sInf S) with h | h
  · refine ⟨x, hr x, fun z hz => ?_⟩
    linarith [hl z hz]
  · have hne : S.Nonempty := ⟨d x, x, hr x, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne (show sInf S < (d x + sInf S) / 2 by linarith)
    refine ⟨y, hy, fun z hz => ?_⟩
    linarith [hl z hz]

/-- A distance function on a nonempty closed set has a point with no further
improvement greater than half the distance moved. The point is at least as
close to the target as the initial point. -/
theorem variational_distance {E : Type*} [MetricSpace E] [CompleteSpace E]
    (K : Set E) (hc : IsClosed K) (u g : E) (hu : u ∈ K) :
    ∃ f ∈ K, dist f g ≤ dist u g ∧
      ∀ y ∈ K, dist f g ≤ dist y g + (1/2 : ℝ) * dist y f := by
  let : CompleteSpace K := @IsClosed.completeSpace_coe _ _ _ _ hc
  let d (x : K) := dist x.val g
  let R (x y : K) := d y + (1/2 : ℝ) * dist y x ≤ d x
  have hr (x : K) : R x x := by simp [R]
  have htrans {x y z : K} (hxy : R x y) (hyz : R y z) : R x z := by
    unfold R at *
    linarith [dist_triangle z y x]
  choose step hstep hbest using variational_step d (fun _ => dist_nonneg) R hr
  let x (n : ℕ) : K := step^[n] ⟨u, hu⟩
  have hs (n : ℕ) : x (n+1) = step (x n) := Function.iterate_succ_apply' _ _ _
  have hdown (n m : ℕ) (hnm : n ≤ m) : R (x n) (x m) := by
    induction m, hnm using Nat.le_induction with
    | base => exact hr _
    | succ m _ ih => rw [hs]; exact htrans ih (hstep _)
  have hanti : Antitone (fun n => d (x n)) := by
    intro n m hnm
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hdown n m hnm)
  have hb : BddBelow (Set.range fun n => d (x n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact dist_nonneg
  have hC : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_atTop_ciInf hanti hb).eventually_lt_const
      (lt_add_of_pos_right _ (half_pos hε))).exists
    refine ⟨n, fun m hnm => ?_⟩
    have h := hdown n m hnm
    unfold R at h
    linarith [ciInf_le hb m]
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hC
  have hd : Tendsto (fun n => d (x n)) atTop (𝓝 (d f)) :=
    (continuous_subtypeVal.continuousAt.tendsto.comp hf).dist tendsto_const_nhds
  have hlim (n : ℕ) : R (x n) f := by
    apply le_of_tendsto (hd.add ((hf.dist tendsto_const_nhds).const_mul (1/2 : ℝ)))
    exact (eventually_ge_atTop n).mono fun m hm => hdown n m hm
  refine ⟨f.val, f.property, ?_, ?_⟩
  · change d f ≤ d (x 0)
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hlim 0)
  · intro y hy
    let z : K := ⟨y, hy⟩
    change d f ≤ d z + (1/2 : ℝ) * dist z f
    by_contra! h
    have hz (n : ℕ) : R (x n) z := htrans (hlim n) h.le
    have hfinal : 2 * d f ≤ d f + d z := by
      refine le_of_tendsto_of_tendsto ((hd.comp (tendsto_add_atTop_nat 1)).const_mul 2)
        (hd.add_const (d z)) (Eventually.of_forall fun n => ?_)
      change 2 * d (x (n+1)) ≤ d (x n) + d z
      rw [hs]
      exact hbest _ _ (hz n)
    linarith [dist_nonneg (x := z) (y := f)]

end TI

#print axioms TI.variational_distance
