import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Uniform53

private theorem coprime_of_congruent {x a m : ℕ} (h : x ≡ a [MOD m])
    (ha : a.Coprime m) : x.Coprime m := by
  change x.gcd m = 1
  rw [h.gcd_eq]
  exact ha

/-- At every dyadic level, primes providing a repeated factor 3 may be selected
with arbitrarily large odd multipliers coprime to any prescribed positive integer. -/
theorem exists_seed_progression (k M B : ℕ) (hM : 0 < M) :
    ∃ d q : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧ q.Prime ∧
      q = 2^(k+1)*d+1 ∧ q % 53 = 2 ∧ 9 ∣ q+1 := by
  classical
  let T := (insert 53 M.primeFactors).filter fun p => p ≠ 2 ∧ p ≠ 3
  let P := ∏ p ∈ T, p
  let L := 2^(k+1)
  let U := 2^(k+2)
  have hU : U = 2 * L := by
    change 2^(k+1+1) = 2 * 2^(k+1)
    rw [pow_succ, Nat.mul_comm]
  have Lpos : 0 < L := by dsimp [L]; positivity
  have params {p : ℕ} (hp : p ∈ T) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    obtain ⟨hmem, h2, h3⟩ := Finset.mem_filter.mp hp
    refine ⟨?_, h2, h3⟩
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide +kernel
    · exact Nat.prime_of_mem_primeFactors hmem
  have h2P : Nat.Coprime 2 P := Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes Nat.prime_two (params hp).1).mpr (Ne.symm (params hp).2.1)
  have h3P : Nat.Coprime 3 P := Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes Nat.prime_three (params hp).1).mpr (Ne.symm (params hp).2.2)
  have Ppos : 0 < P := Finset.prod_pos fun p hp => (params hp).1.pos
  have h9P : Nat.Coprime 9 P := by simpa using h3P.pow_left 2
  have hUP : Nat.Coprime U (9*P) :=
    ((Nat.coprime_mul_iff_right).mpr ⟨by decide, h2P⟩ :
      Nat.Coprime 2 (9*P)).pow_left (k+2)
  obtain ⟨x, x9, xP⟩ := Nat.chineseRemainder h9P 8 2
  have hx : x.Coprime (9*P) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_of_congruent x9 (by decide), coprime_of_congruent xP h2P⟩
  have two_dvd : 2 ∣ L := by dsimp [L]; exact dvd_pow_self 2 (by omega)
  have hplus : L+1 ≡ 1 [MOD 2] := by
    simpa using two_dvd.modEq_zero_nat.add_right 1
  have hoddU : (L+1).Coprime U :=
    (coprime_of_congruent hplus (by decide)).pow_right (k+2)
  obtain ⟨a, aU, ax⟩ := Nat.chineseRemainder hUP (L+1) x
  have ha : a.Coprime (U*(9*P)) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_of_congruent aU hoddU, coprime_of_congruent ax hx⟩
  have Upos : 0 < U := by dsimp [U]; positivity
  have hmod : U*(9*P) ≠ 0 := by positivity
  obtain ⟨q, hqbound, hq, hqa⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (L*(B+1)+1) hmod ha
  have qU : q ≡ L+1 [MOD U] :=
    (hqa.of_dvd (dvd_mul_right U (9*P))).trans aU
  have qx : q ≡ x [MOD 9*P] :=
    (hqa.of_dvd (dvd_mul_left (9*P) U)).trans ax
  have q9 : q ≡ 8 [MOD 9] := (qx.of_dvd (dvd_mul_right 9 P)).trans x9
  have qP : q ≡ 2 [MOD P] := (qx.of_dvd (dvd_mul_left P 9)).trans xP
  have hlarge : L+1 ≤ q := by
    have hb : L ≤ L*(B+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    omega
  obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd' hlarge).mp qU.symm
  let d := 2*z+1
  have hform : q = L*d+1 := by
    calc q = (q-(L+1))+(L+1) := (Nat.sub_add_cancel hlarge).symm
         _ = L*d+1 := by rw [hz, hU]; dsimp [d]; ring
  have hbig : B < d := by
    by_contra! hsmall
    have hp := Nat.mul_le_mul_left L hsmall
    rw [Nat.mul_add, Nat.mul_one] at hqbound
    omega
  have hpP {p : ℕ} (hp : p ∈ T) : p ∣ P := Finset.dvd_prod_of_mem id hp
  have h53T : 53 ∈ T := by norm_num [T]
  have h53 := qP.of_dvd (hpP h53T)
  have qplus : 9 ∣ q+1 := Nat.modEq_zero_iff_dvd.mp
    ((q9.add_right 1).trans (by decide : 8+1 ≡ 0 [MOD 9]))
  refine ⟨d, q, hbig, ⟨z, rfl⟩, ?_, hq, hform, ?_, qplus⟩
  · apply Nat.coprime_of_dvd
    intro p pp pd pM
    by_cases h2 : p = 2
    · subst p
      dsimp [d] at pd
      omega
    have q2 : q ≡ 2 [MOD p] := by
      by_cases h3 : p = 3
      · subst p
        exact (q9.of_dvd (by decide : 3 ∣ 9)).trans (by decide)
      · apply qP.of_dvd
        apply hpP
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_insert_of_mem (pp.mem_primeFactors pM hM.ne'), h2, h3⟩
    have dvdLd : p ∣ L*d := dvd_mul_of_dvd_right pd _
    have q1 : q ≡ 1 [MOD p] := by
      rw [hform]
      simpa using dvdLd.modEq_zero_nat.add_right 1
    have impossible := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp (q1.symm.trans q2)
    exact pp.not_dvd_one (by simpa using impossible)
  · exact h53

end Uniform53

namespace Level18Uniform

/-- A prime that is 2 modulo 53 sees 53 as a quadratic nonresidue.
Writing its half-exponent as 2^k d gives the indicated factor of a shifted power. -/
theorem reciprocity_seed {k d q : ℕ} (hq : q.Prime)
    (hshape : q = 2 ^ (k + 1) * d + 1) (hres : q % 53 = 2) :
    q ∣ 53 ^ (2 ^ k * d) + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 53) := ⟨by decide +kernel⟩
  have hdouble : q = 2 * (2 ^ k * d) + 1 := by
    calc
      q = 2 ^ (k + 1) * d + 1 := hshape
      _ = 2 * (2 ^ k * d) + 1 := by rw [pow_succ]; ring
  have hodd : q ≠ 2 := by omega
  have hhalf : q / 2 = 2 ^ k * d := by omega
  have hresZ : (q : ℤ) % 53 = 2 := by exact_mod_cast hres
  have hsym : legendreSym q 53 = -1 := by
    calc
      legendreSym q 53 = legendreSym 53 (q : ℤ) :=
        legendreSym.quadratic_reciprocity_one_mod_four (p := 53) (q := q) (by decide) hodd
      _ = legendreSym 53 ((q : ℤ) % 53) := legendreSym.mod 53 q
      _ = legendreSym 53 2 := by rw [hresZ]
      _ = -1 := by
        rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight] <;> decide
  have hpower : (53 : ZMod q) ^ (2 ^ k * d) = -1 := by
    simpa only [hsym, hhalf, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using
      (legendreSym.eq_pow q (53 : ℤ)).symm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hpower, neg_add_cancel]

end Level18Uniform

#print axioms Uniform53.exists_seed_progression
#print axioms Level18Uniform.reciprocity_seed
