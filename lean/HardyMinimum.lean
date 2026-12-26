module

public import HardyCyclic

@[expose] public section

/-!
# Nearest normalized zero-free functions

Apply weak compactness to the differences from the prescribed vector.
The limit of these differences has norm at most the infimum of the distances.
Adding back the prescribed vector preserves coefficient convergence, so the
zero-free limit lemma applies to the minimizing sequence.
-/

open Filter Topology
noncomputable section

namespace TI.Hardy

/-- Every vector admits a nearest zero-free function with constant coefficient one. -/
theorem closest_zeroFree {σ : ℕ → ℝ} (hσ : SPlus σ)
    {e : H} (he : ∀ z : ℂ, ‖z‖ < 1 → eval σ e z = 1) (g : H) :
    ∃ f : H, coeff σ f 0 = 1 ∧ NoZeros σ f ∧
      ∀ y : H, coeff σ y 0 = 1 → NoZeros σ y → ‖f - g‖ ≤ ‖y - g‖ := by
  classical
  let s := {t : ℝ | ∃ y : H, coeff σ y 0 = 1 ∧ NoZeros σ y ∧ ‖y - g‖ = t}
  have hs : s.Nonempty := by
    refine ⟨‖e - g‖, e, ?_, fun z hz => ?_, rfl⟩
    · rw [← eval_zero]
      exact he 0 (by simp)
    · rw [he z hz]
      exact one_ne_zero
  have hb : BddBelow s := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, _, rfl⟩
    exact norm_nonneg _
  obtain ⟨R, _, hR, hlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have happrox (n : ℕ) : ∃ y : H, coeff σ y 0 = 1 ∧ NoZeros σ y ∧
      ‖y - g‖ ≤ sInf s + (1 - R n) := by
    obtain ⟨_, ⟨y, hy, hy', rfl⟩, ht⟩ :=
      exists_lt_of_csInf_lt hs (lt_add_of_pos_right (sInf s) (sub_pos.mpr (hR n).2))
    exact ⟨y, hy, hy', ht.le⟩
  choose u hu₀ huf hud using happrox
  have hd (n) : ‖u n - g‖ ≤ sInf s + 1 :=
    (hud n).trans (add_le_add_right (sub_le_self 1 (hR n).1.le) _)
  have hu (n) : ‖u n‖ ≤ sInf s + 1 + ‖g‖ :=
    (norm_le_norm_sub_add (u n) g).trans (add_le_add_left (hd n) _)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have ht : Tendsto R (U : Filter ℕ) (𝓝 1) := hlim.mono_left (Ultrafilter.of_le _)
  have hbound : Tendsto (fun n => sInf s + (1 - R n)) (U : Filter ℕ) (𝓝 (sInf s)) := by
    simpa using (ht.const_sub 1).const_add (sInf s)
  have htop : IsClosed ((⊤ : Submodule ℂ H) : Set H) := isClosed_univ
  obtain ⟨v, _, hv, hcoeff, _⟩ := coeff_limit σ htop U (u := fun n => u n - g)
    (fun _ => Submodule.mem_top) hd hud hbound
  have hc (k : ℕ) : Tendsto (fun n => coeff σ (u n) k) (U : Filter ℕ)
      (𝓝 (coeff σ (v + g) k)) := by
    have hadd (x : H) : coeff σ (x + g) k = coeff σ x k + coeff σ g k := add_div _ _ _
    rw [hadd]
    refine ((hcoeff k).add_const (coeff σ g k)).congr fun n => ?_
    rw [← hadd, sub_add_cancel]
  obtain ⟨hf₀, hfree⟩ := zeroFreeVector_limit hσ U ht hu hu₀
    (fun n z hz => huf n z (hz.trans_lt (hR n).2)) hc
  refine ⟨v + g, hf₀, fun z hz => ?_, fun y hy₀ hy => ?_⟩
  · obtain ⟨w, hw, hsum⟩ := hfree z hz
    rwa [eval, hsum.tsum_eq]
  · rw [add_sub_cancel_right]
    exact hv.trans (csInf_le hb ⟨y, hy₀, hy, rfl⟩)

end TI.Hardy

#print axioms TI.Hardy.closest_zeroFree
