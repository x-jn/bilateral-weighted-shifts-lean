module

public import HardyMinimum
public import HardySeparation

@[expose] public section

/-!
# A single zero-free noncyclic vector for every weight in S⁺

The target function has value one at the origin and a zero at 1/2.
A nearest normalized zero-free function is noncyclic. In particular the
construction does not require an invariant subspace to start with.
-/

open Filter Topology
noncomputable section
namespace TI.Hardy

/-- The one-sided coefficient model always admits multiplication by z. -/
theorem exists_shift (σ : ℕ → ℝ) (hσ : SPlus σ) : ∃ Z : H →L[ℂ] H, IsZ σ Z := by
  obtain ⟨C, hC, _⟩ := hσ.adjacent
  let a : ℤ → ℂ →L[ℂ] ℂ := fun n =>
    (σ (n.toNat + 1) / σ n.toNat : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  have ha (j : ℤ) : ‖a j‖ ≤ C := by
    unfold a
    rw [norm_smul, norm_one, mul_one, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hσ.pos _).le, Real.norm_of_nonneg (hσ.pos _).le]
    exact (div_le_iff₀ (hσ.pos _)).mpr (hC _)
  obtain ⟨T, hT⟩ := TI.exists_shift 2 a C ha
  have ht (x : Lp 2) (n : ℤ) :
      T x (n + 1) = (σ (n.toNat + 1) / σ n.toNat : ℂ) * x n := hT x n
  have hneg (x : H) (n : ℤ) (hn : n ≤ 0) : T x.val n = 0 := by
    have he := ht x.val (n-1)
    rw [sub_add_cancel, (mem_positive _).mp x.property _ (by omega), mul_zero] at he
    exact he
  have hi (x : Lp 2) (hx : x ∈ positive) : T x ∈ positive :=
    (mem_positive _).mpr fun n hn => hneg ⟨x,hx⟩ n hn.le
  refine ⟨T.restrict hi, fun x => ⟨?_, fun n => ?_⟩⟩
  · change T x.val 0 / (σ 0 : ℂ) = 0
    rw [hneg _ _ le_rfl, zero_div]
  · change T x.val ((n+1 : ℕ) : ℤ) / (σ (n+1) : ℂ) = x.val n / (σ n : ℂ)
    rw [Nat.cast_add, Nat.cast_one, ht, Int.toNat_natCast, div_mul_eq_mul_div,
      div_right_comm, mul_div_cancel_left₀]
    exact_mod_cast (hσ.pos (n+1)).ne'

/-- The constant one in weighted coordinates. -/
theorem exists_one (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ e : H, ∀ z : ℂ, ‖z‖ < 1 → eval σ e z = 1 := by
  obtain ⟨e, he⟩ := exists_coeff hσ.pos (fun n => if n = 0 then 1 else 0)
    (summable_of_ne_finset_zero (s := {0}) (by
      intro n hn
      simp at hn
      simp [hn]))
  refine ⟨e, fun z _ => ?_⟩
  unfold eval
  rw [tsum_eq_single 0]
  · simp [he]
  · intro n hn
    simp [he, hn]

/-- A nearest normalized zero-free function to a normalized function
with a zero in the disc is noncyclic. -/
theorem nearest_noncyclic {σ : ℕ → ℝ} (hσ : SPlus σ) {Z : H →L[ℂ] H} (hZ : IsZ σ Z)
    (g : H) (hg : coeff σ g 0 = 1) (hz : ¬ NoZeros σ g) :
    ∃ f : H, coeff σ f 0 = 1 ∧ NoZeros σ f ∧ ¬ Cyclic Z f ∧
      ∀ y : H, coeff σ y 0 = 1 → NoZeros σ y → ‖f - g‖ ≤ ‖y - g‖ := by
  obtain ⟨_, he⟩ := exists_one σ hσ
  obtain ⟨f, hf, hfz, hmin⟩ := closest_zeroFree hσ he g
  have hne : f ≠ g := by rintro rfl; exact hz hfz
  exact ⟨f, hf, hfz, noncyclic_of_closest hσ hZ g f hg hf hfz hne hmin, hmin⟩

/-- The assertion for any implementation of multiplication by z. -/
theorem exists_noncyclic {σ : ℕ → ℝ} (hσ : SPlus σ) {Z : H →L[ℂ] H} (hZ : IsZ σ Z) :
    ∃ f : H, coeff σ f 0 = 1 ∧ NoZeros σ f ∧ ¬ Cyclic Z f := by
  obtain ⟨e, he⟩ := exists_one σ hσ
  let g := e + (-2 : ℂ) • Z e
  have hval (z : ℂ) (hz : ‖z‖ < 1) : eval σ g z = 1 - 2 * z := by
    unfold g
    rw [eval_add hσ _ _ hz, eval_smul hσ _ _ hz, z_evaluation hσ hZ _ _ hz, he z hz]
    ring
  have hg : coeff σ g 0 = 1 := by
    rw [← eval_zero, hval 0 (by simp)]
    ring
  have hz : ¬ NoZeros σ g := by
    intro h
    have hh : ‖(1/2 : ℂ)‖ < 1 := by norm_num
    apply h _ hh
    rw [hval _ hh]
    ring
  obtain ⟨f, hf, hfz, hnc, _⟩ := nearest_noncyclic hσ hZ g hg hz
  exact ⟨f, hf, hfz, hnc⟩

/-- The question following Problem 3 on page 218 of Esterle--Volberg.
One vector witnesses every nonvanishing condition and has proper closed orbit span. -/
theorem zeroFree_noncyclic (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧ ∃ f : H, coeff σ f 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ v : ℂ, v ≠ 0 ∧ HasSum (fun n => coeff σ f n * z ^ n) v) ∧
      (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure ≠ ⊤ := by
  obtain ⟨Z, hZ⟩ := exists_shift σ hσ
  obtain ⟨f, hf, hfree, hnc⟩ := exists_noncyclic hσ hZ
  exact ⟨Z, hZ, f, hf, fun z hz => ⟨eval σ f z, hfree z hz,
    (Summable.of_norm (coeff_summable hσ f z hz)).hasSum⟩, hnc⟩

end TI.Hardy

#print axioms TI.Hardy.nearest_noncyclic
#print axioms TI.Hardy.zeroFree_noncyclic
