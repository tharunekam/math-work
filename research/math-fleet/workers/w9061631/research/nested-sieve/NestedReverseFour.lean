import NestedFiniteBankEscape
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Infinite masked primes with a genuine second nested obstruction at the
fixed divisor 4, whose positive multipliers all exceed any prescribed bound. -/

namespace SierpinskiNestedEscape

/-- For each prescribed congruence neighborhood of 1, a fixed multiplier and
a reduced subprogression supply the divisor 4 for every prime in that
subprogression. -/
theorem second_at_four_in_neighborhood {M : ℕ} (mpos : 0<M) (L : ℕ) :
    ∃ p s : ℕ, p.Prime ∧ L<p ∧ p ≡ 1 [MOD M] ∧ 0<s ∧
      4 ∣ s*p+1 ∧ 5*s ∣ p+4 := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mpos.ne'
  let A := 20*(K+1)
  let s := 16*K+15
  let t := 16*K+11
  let r := 1+A*t
  have rA : r.Coprime A := by
    dsimp only [r]
    rw [Nat.coprime_add_mul_left_left]
    simp
  have four_A : 4 ∣ A := ⟨5*(K+1),by dsimp [A]; ring⟩
  have rfour : r.Coprime 4 := rA.coprime_dvd_right four_A
  have sdiv : s ∣ r+4 := ⟨5*(4*K+3),by dsimp [s,r,A,t]; ring⟩
  have addco : r.Coprime (r+4) := Nat.coprime_self_add_right.mpr rfour
  have cop : r.Coprime (A*s) := Nat.coprime_mul_iff_right.mpr
    ⟨rA,addco.coprime_dvd_right sdiv⟩
  have spos : 0<s := by dsimp [s]; omega
  have apos : 0<A := by dsimp [A]; omega
  obtain ⟨p,pl,prime,pc⟩ := Nat.forall_exists_prime_gt_and_modEq L (Nat.mul_pos apos spos).ne' cop
  have rone : r ≡ 1 [MOD A] := by
    change (1+A*t)%A=1%A
    simp
  have pone := (pc.of_dvd (show A ∣ A*s from ⟨s,rfl⟩)).trans rone
  have old : K+1 ∣ A := ⟨20,by dsimp [A]; ring⟩
  refine ⟨p,s,prime,pl,pone.of_dvd old,spos,?_,?_⟩
  · have modfour := pone.of_dvd four_A
    have sum : s*p+1 ≡ s+1 [MOD 4] := by
      simpa only [Nat.mul_one] using (modfour.mul_left s).add_right 1
    have good : 4 ∣ s+1 := ⟨4*K+4,by dsimp [s]; ring⟩
    exact Nat.modEq_zero_iff_dvd.mp (sum.trans (Nat.modEq_zero_iff_dvd.mpr good))
  · have d : 5*s ∣ A*s := ⟨4*(K+1),by dsimp [A]; ring⟩
    have good : 5*s ∣ r+4 := ⟨4*K+3,by dsimp [r,A,t,s]; ring⟩
    exact Nat.modEq_zero_iff_dvd.mp
      (((pc.of_dvd d).add_right 4).trans (Nat.modEq_zero_iff_dvd.mpr good))

/-- Even at the single divisor 4, restricted multiplier searches miss actual
second-branch witnesses on arbitrarily large primes passing all the masks and
all forward tests through the prescribed divisor bound. -/
theorem unbounded_second_multiplier_for_four (B L : ℕ) (four : 4≤B) :
    ∃ p s : ℕ, p.Prime ∧ L<p ∧ boundedRegion B p ∧ B<s ∧ 4 ∣ s*p+1 ∧
      5*s ∣ p+4 := by
  have positive : 0<escapePeriod B := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨p,s,prime,large,one,sp,hit,reverse⟩ := second_at_four_in_neighborhood positive L
  have region := boundedRegion_of_one one
  have greater : B<s := by
    by_contra! small
    exact region.2.2.2 s 4 sp (by decide) small four hit reverse
  exact ⟨p,s,prime,large,region,greater,hit,reverse⟩

end SierpinskiNestedEscape
