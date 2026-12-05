import Mathlib
import DedekindLocal

/-! Transport from rational primes to prime ideals, using the degree formula in the
pinned Mathlib. This module has no dependency on an Euler-product theorem. -/
open scoped NumberField
namespace W39.DegreeOne

open W39.DedekindLocal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

abbrev PrimeIdeal := {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥}

def HasDegreeOne (p : Nat.Primes) : Prop :=
  ∃ Q : Above K p, Q.val.inertiaDeg ℤ = 1

theorem ideal_above_rational_prime (I : PrimeIdeal K) :
    ∃ p : Nat.Primes, ∃ Q : Above K p, Q.val = I.val := by
  classical
  haveI : I.val.IsPrime := I.prop.1
  haveI : I.val.IsMaximal := I.prop.1.isMaximal I.prop.2
  obtain ⟨p, _, _, hmem, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow I.val
  let q : Nat.Primes := ⟨p,hp⟩
  have hnp : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm : (rationalIdeal q).IsMaximal :=
    ((Ideal.span_singleton_prime hnp).mpr (Nat.prime_iff_prime_int.mp hp)).isMaximal
      (by simpa [rationalIdeal, q] using hnp)
  have hle : rationalIdeal q ≤ I.val.under ℤ := by
    apply Ideal.span_le.mpr
    intro x hx
    have hxp : x = (p : ℤ) := Set.mem_singleton_iff.mp hx
    subst x
    change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ I.val
    simpa using hmem
  haveI : I.val.LiesOver (rationalIdeal q) :=
    ⟨hm.eq_of_le (Ideal.IsPrime.under ℤ I.val).ne_top hle⟩
  exact ⟨q, Ideal.primesOver.mk (rationalIdeal q) I.val, rfl⟩

theorem ideal_reciprocals_summable_of_degree_one
    (h : Summable (fun p : {p : Nat.Primes // HasDegreeOne K p} => 1 / (p.val : ℝ))) :
    Summable (fun I : PrimeIdeal K => 1 / (I.val.absNorm : ℝ)) := by
  classical
  let first (p : Nat.Primes) : ℝ := if HasDegreeOne K p then 1/(p : ℝ) else 0
  have hf : Summable first := by
    have h' : Summable ((fun p : Nat.Primes => 1/(p : ℝ)) ∘
        ((↑) : {p : Nat.Primes | HasDegreeOne K p} → Nat.Primes)) := h
    refine (summable_subtype_iff_indicator.mp h').congr ?_
    intro p
    by_cases hp : HasDegreeOne K p <;> simp [Set.indicator, Set.piecewise, first, hp]
  have hp2 : Summable (fun p : Nat.Primes => (1/(p : ℝ))^2) := by
    convert (Nat.Primes.summable_rpow (r := (-2 : ℝ))).mpr (by norm_num) using 1
    funext p
    rw [Real.rpow_neg (show 0 ≤ (p : ℝ) by positivity), Real.rpow_two]
    simp [one_div]
  have hn (p : Nat.Primes) : 0 ≤ first p + (1 / (p : ℝ))^2 := by
    dsimp [first]; split <;> positivity
  have hq (p : Nat.Primes) (Q : Above K p) :
      1/(Q.val.absNorm : ℝ) ≤ first p + (1/(p : ℝ))^2 := by
    have pp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
    have fpos := Q.val.inertiaDeg_pos ℤ
    have power (k : ℕ) (hk : k ≤ Q.val.inertiaDeg ℤ) : p.val^k ≤ Q.val.absNorm := by
      rw [← Ideal.pow_inertiaDeg p.val Q.val]; exact Nat.pow_le_pow_right p.prop.pos hk
    by_cases hg : HasDegreeOne K p
    · have hpn : (p : ℝ) ≤ Q.val.absNorm := by
        exact_mod_cast (show p.val ≤ Q.val.absNorm by simpa using power 1 fpos)
      exact (one_div_le_one_div_of_le pp hpn).trans (by simp [first,hg])
    · have hne : Q.val.inertiaDeg ℤ ≠ 1 := fun e => hg ⟨Q,e⟩
      have hpn : (p : ℝ)^2 ≤ Q.val.absNorm := by exact_mod_cast power 2 (by omega)
      simpa [first,hg,one_div,inv_pow] using one_div_le_one_div_of_le (sq_pos_of_pos pp) hpn
  let wt (z : Σ p : Nat.Primes, Above K p) : ℝ := 1/(z.2.val.absNorm : ℝ)
  have hw : Summable wt := by
    apply (summable_sigma_of_nonneg (fun z => by dsimp [wt]; positivity)).mpr
    refine ⟨fun p => Summable.of_finite, ?_⟩
    apply ((hf.add hp2).mul_left (Module.finrank ℤ (𝓞 K) : ℝ)).of_nonneg_of_le
    · intro p; apply tsum_nonneg; intro Q; dsimp [wt]; positivity
    · intro p
      rw [tsum_fintype]
      calc
        _ ≤ ∑ _Q : Above K p, (first p + (1/(p : ℝ))^2) := Finset.sum_le_sum (fun Q _ => hq p Q)
        _ = (Fintype.card (Above K p) : ℝ) * (first p + (1/(p : ℝ))^2) := by simp [mul_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast above_card_le K p) (hn p)
  choose p Q hQ using ideal_above_rational_prime K
  let address (I : PrimeIdeal K) : Σ p : Nat.Primes, Above K p := ⟨p I,Q I⟩
  have hi : Function.Injective address := by
    intro I J hIJ
    apply Subtype.ext
    have eq := congrArg (fun z : Σ p : Nat.Primes, Above K p => z.2.val) hIJ
    simpa [address, hQ] using eq
  exact (hw.comp_injective hi).congr (fun I => by simp [Function.comp_apply,wt,address,hQ])

end
end W39.DegreeOne

#print axioms W39.DegreeOne.ideal_above_rational_prime
#print axioms W39.DegreeOne.ideal_reciprocals_summable_of_degree_one
