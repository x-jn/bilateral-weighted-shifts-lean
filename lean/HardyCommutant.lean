module

public import HardyCorollary
public import Commutant

@[expose] public section

/-!
# The commutant of the one-sided weighted Hardy shift

We extend a commuting operator to the bilateral coefficient space by
orthogonal projection onto the nonnegative coordinates. Modulation there
extracts individual diagonals. The columns on nonnegative indices come
from the image of the constant function. Thus every negative diagonal
vanishes and every nonnegative diagonal is a multiple of a power of the
shift. Fourier synthesis gives strong approximation by polynomials.
-/

open scoped ENNReal
noncomputable section
namespace TI.Hardy

variable {σ : ℕ → ℝ} {Z : H →L[ℂ] H}

private lemma shifted_coordinate (hσ : SPlus σ) (hZ : IsZ σ Z) (x : H) (j n : ℕ) :
    ((Z ^ j) x).val n = (if j ≤ n then coeff σ x (n - j) else 0) * (σ n : ℂ) := by
  have hσn : (σ n : ℂ) ≠ 0 := by exact_mod_cast (hσ.pos n).ne'
  apply (div_eq_iff hσn).mp
  change coeff σ ((Z ^ j) x) n = _
  clear hσn
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change coeff σ (Z ((Z ^ j) x)) n = _
    cases n with
    | zero => simpa using (hZ ((Z ^ j) x)).1
    | succ n => rw [(hZ _).2, ih]; simp

private lemma monomial_single (hσ : SPlus σ) (hZ : IsZ σ Z)
    {e : H} (he : ∀ n : ℕ, coeff σ e n = if n = 0 then 1 else 0) (j : ℕ) :
    ((Z ^ j) e).val = lp.single 2 (j : ℤ) (σ j : ℂ) := by
  apply lp.ext
  funext k
  rcases lt_or_ge k 0 with hk | hk
  · rw [(mem_positive _).mp ((Z ^ j) e).property k hk, lp.single_apply_ne _ _ _ (by omega)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [shifted_coordinate hσ hZ]
  by_cases h : n = j
  · subst n
    rw [ite_eq_left le_rfl, Nat.sub_self, he, ite_eq_left rfl, one_mul, lp.single_apply_self]
  rw [lp.single_apply_ne _ _ _ (by omega)]
  by_cases hj : j ≤ n
  · rw [ite_eq_left hj, he, ite_eq_right (by omega : n - j ≠ 0), zero_mul]
  · rw [ite_eq_right hj, zero_mul]

private lemma column_entry (hσ : SPlus σ) (hZ : IsZ σ Z)
    {e : H} (he : ∀ n : ℕ, coeff σ e n = if n = 0 then 1 else 0)
    {C : H →L[ℂ] H} (hC : C ∘L Z = Z ∘L C)
    {B : Lp 2 →L[ℂ] Lp 2} (hB : ∀ y : H, B y.val = (C y).val)
    (x : H) (n : ℤ) (j : ℕ) :
    x.val j * ent B n j = coeff σ x j * ((Z ^ j) (C e)).val n := by
  have hpow : C ((Z ^ j) e) = (Z ^ j) (C e) :=
    congrArg (fun T : H →L[ℂ] H => T e) ((show Commute C Z from hC).pow_right j).eq
  have hs : x.val j • (lp.single 2 (j : ℤ) (1 : ℂ) : Lp 2) =
      coeff σ x j • ((Z ^ j) e).val := by
    have hσj : (σ j : ℂ) ≠ 0 := by exact_mod_cast (hσ.pos j).ne'
    rw [monomial_single hσ hZ he, ← lp.single_smul, ← lp.single_smul,
      smul_eq_mul, smul_eq_mul, mul_one, coeff, div_mul_cancel₀ _ hσj]
  have hw := congrArg B hs
  rw [map_smul, map_smul, hB, hpow] at hw
  exact congrArg (fun u : Lp 2 => u n) hw

private lemma hardy_diagonal (hσ : SPlus σ) (hZ : IsZ σ Z)
    {e : H} (he : ∀ n : ℕ, coeff σ e n = if n = 0 then 1 else 0)
    {C : H →L[ℂ] H} (hC : C ∘L Z = Z ∘L C)
    {B : Lp 2 →L[ℂ] Lp 2} (hB : ∀ y : H, B y.val = (C y).val)
    (hpos : ∀ y : Lp 2, B y ∈ positive) (x : H) (k : ℤ) :
    AddCircle.fourierCoeff (fun t => modulation 2 t (B (modulation 2 (-t) x.val))) k =
      (if k < 0 then (0 : H) else coeff σ (C e) k.toNat • (Z ^ k.toNat) x).val := by
  apply lp.ext
  funext n
  rw [modulation_coeff (p := 2) ENNReal.ofNat_ne_top B x.val n k]
  rcases lt_or_ge n 0 with hn | hn
  · rw [ent, (mem_positive _).mp (hpos _) n hn, mul_zero]
    exact ((mem_positive _).mp (Subtype.property _) n hn).symm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rcases lt_or_ge ((n : ℤ) - k) 0 with hj | hj
  · have hk : ¬ k < 0 := by omega
    have hkn : ¬ k.toNat ≤ n := by omega
    rw [(mem_positive _).mp x.property _ hj, zero_mul, ite_eq_right hk]
    change 0 = coeff σ (C e) k.toNat * ((Z ^ k.toNat) x).val n
    rw [shifted_coordinate hσ hZ, ite_eq_right hkn, zero_mul, mul_zero]
  obtain ⟨j, hj'⟩ := Int.eq_ofNat_of_zero_le hj
  rw [hj', column_entry hσ hZ he hC hB, shifted_coordinate hσ hZ]
  by_cases hk : k < 0
  · rw [ite_eq_left hk, ite_eq_right (by omega : ¬ j ≤ n), zero_mul, mul_zero,
      show (0 : H).val n = 0 from rfl]
  · rw [ite_eq_right hk, ite_eq_left (by omega : j ≤ n)]
    change coeff σ x j * (coeff σ (C e) (n - j) * (σ n : ℂ)) =
      coeff σ (C e) k.toNat * ((Z ^ k.toNat) x).val n
    rw [shifted_coordinate hσ hZ, ite_eq_left (by omega : k.toNat ≤ n),
      show n - j = k.toNat by omega, show n - k.toNat = j by omega]
    ring

/-- A bounded operator on the coefficient space commutes with multiplication
by z exactly when it belongs to the strong operator closure of polynomials
in that shift. The product topology on functions is pointwise norm convergence. -/
theorem commutes_iff_mem_polynomial_closure (hσ : SPlus σ) (hZ : IsZ σ Z)
    (C : H →L[ℂ] H) :
    C ∘L Z = Z ∘L C ↔
      (fun x => C x) ∈ closure
        (Submodule.span ℂ (Set.range (fun n : ℕ => fun x => (Z ^ n) x)) : Set (H → H)) := by
  constructor
  · intro hC
    let : CompleteSpace H := @IsClosed.completeSpace_coe _ _ _ _ positive_closed
    obtain ⟨e, he⟩ := exists_coeff hσ.pos (fun n => if n = 0 then 1 else 0)
      (summable_of_ne_finset_zero (s := {0}) (by
        intro n hn
        simp at hn
        simp [hn]))
    let Q : Lp 2 →L[ℂ] H := positive.orthogonalProjectionOnto
    have hQ (x : H) : Q x.val = x :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
    let B := positive.subtypeL ∘L C ∘L Q
    have hB (y : H) : B y.val = (C y).val := by
      change (C (Q y.val)).val = _
      rw [hQ]
    have hpos (y : Lp 2) : B y ∈ positive := (C (Q y)).property
    let P := Submodule.span ℂ (Set.range (fun n : ℕ => fun x => (Z ^ n) x))
    let F (t : UnitAddCircle) (x : H) := Q (modulation 2 t (B (modulation 2 (-t) x.val)))
    have hF (x : H) : Continuous (fun t => F t x) :=
      Q.continuous.comp (continuous_conjugated_orbit ENNReal.ofNat_ne_top B x.val)
    have hd (k : ℤ) (x : H) : AddCircle.fourierCoeff (fun t => F t x) k =
        if k < 0 then 0 else coeff σ (C e) k.toNat • (Z ^ k.toNat) x := by
      unfold F
      rw [← map_circle_coeff (continuous_conjugated_orbit ENNReal.ofNat_ne_top B x.val) Q k,
        hardy_diagonal hσ hZ he hC hB hpos x k, hQ]
    have hc (k : ℤ) : (fun x => AddCircle.fourierCoeff (fun t => F t x) k) ∈ P := by
      simp_rw [hd]
      by_cases hk : k < 0
      · simp only [ite_eq_left hk]
        exact P.zero_mem
      · simp only [ite_eq_right hk]
        exact P.smul_mem _ (Submodule.subset_span (Set.mem_range_self k.toNat))
    simpa only [F, neg_zero, modulation_zero, hB, hQ] using
      pointwise_closure_of_fourier P F hF hc 0
  · intro h
    ext1 x
    have hclosed : IsClosed {D : H → H | D (Z x) = Z (D x)} :=
      isClosed_eq (continuous_apply _) (Z.continuous.comp (continuous_apply _))
    refine closure_minimal ?_ hclosed h
    intro D hD
    change D (Z x) = Z (D x)
    induction hD using Submodule.span_induction with
    | mem D hD =>
      obtain ⟨n, rfl⟩ := hD
      exact congrArg (fun S : H →L[ℂ] H => S x) ((Commute.refl Z).pow_left n).eq
    | zero => exact (map_zero Z).symm
    | add D E _ _ hd he => simp only [Pi.add_apply, map_add, hd, he]
    | smul c D _ hd => simp only [Pi.smul_apply, map_smul, hd]

/-- Every closed invariant subspace of the weighted Hardy shift is
invariant under the whole commutant of that shift. -/
theorem hyperinvariant_of_invariant (hσ : SPlus σ) (hZ : IsZ σ Z)
    {N : Submodule ℂ H} (hcl : IsClosed (N : Set H)) (hi : ∀ x ∈ N, Z x ∈ N) :
    ∀ C : H →L[ℂ] H, C ∘L Z = Z ∘L C → ∀ x ∈ N, C x ∈ N := by
  intro C hC x hx
  have hclosed : IsClosed {D : H → H | D x ∈ N} := hcl.preimage (continuous_apply x)
  refine closure_minimal ?_ hclosed ((commutes_iff_mem_polynomial_closure hσ hZ C).mp hC)
  intro D hD
  change D x ∈ N
  induction hD using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨n, rfl⟩ := hD
    change (Z ^ n) x ∈ N
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ']
      exact hi _ ih
  | zero => exact N.zero_mem
  | add D E _ _ hd he => exact N.add_mem hd he
  | smul c D _ hd => exact N.smul_mem c hd

/-- The proper space generated by a single normalized zero-free vector
has index one, division, and invariance under the whole commutant. -/
theorem hyperinvariant_generator (σ : ℕ → ℝ) (hσ : SPlus σ) :
    ∃ Z : H →L[ℂ] H, IsZ σ Z ∧ ∃ f : H, coeff σ f 0 = 1 ∧ NoZeros σ f ∧
      let N := (Submodule.span ℂ (Set.range fun n : ℕ => (Z ^ n) f)).topologicalClosure
      IsClosed (N : Set H) ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ Division σ Z N ∧
        (∀ C : H →L[ℂ] H, C ∘L Z = Z ∘L C → ∀ x ∈ N, C x ∈ N) ∧
        ∃ hi : ∀ x ∈ N, Z x ∈ N, Module.rank ℂ (N ⧸ zRange Z N hi) = 1 := by
  obtain ⟨Z, hZ, f, hf, hz, hc, hb, ht, _, hd, hi, hr⟩ := single_generator σ hσ
  refine ⟨Z, hZ, f, hf, ?_, hc, hb, ht, hd, hyperinvariant_of_invariant hσ hZ hc hi, hi, hr⟩
  intro z h
  obtain ⟨v, hv, hs⟩ := hz z h
  unfold eval
  rw [hs.tsum_eq]
  exact hv

end TI.Hardy
