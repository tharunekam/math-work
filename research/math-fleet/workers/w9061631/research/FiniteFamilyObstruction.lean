import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic

/-! Finite Type-I congruence certificates cannot cover the entire registered
25-mask progression. On an infinite progression of primes, every successful
Type-I witness must have its product `a*d` above any prescribed bound. -/

namespace SierpinskiFiniteFamilyObstruction

/-- In a valid Type-I family the affine modulus cannot divide `1+f`.
If it did, it would also divide one plus the complementary divisor. -/
theorem cannot_fit_one {a d f : ℕ} (ha : 0<a) (hd : 0<d)
    (hfac : f ∣ 5*a^2*d+1) : ¬ 5*a*d ∣ 1+f := by
  let m := 5*a*d
  obtain ⟨e,he⟩ := hfac
  have hfe : f*e = a*m+1 := by dsimp [m]; nlinarith only [he]
  have hm : 5*a ≤ m := by
    exact (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (5*a) (show 1≤d by omega))
  intro hhit
  change m ∣ 1+f at hhit
  have hsum : m ∣ (e+1) + a*m := by
    have hme := Nat.dvd_trans hhit (Nat.dvd_mul_right (1+f) e)
    have eqn : (1+f)*e = (e+1)+a*m := by nlinarith only [hfe]
    rwa [eqn] at hme
  have hediv : m ∣ e+1 := (Nat.dvd_add_iff_left (Nat.dvd_mul_left m a)).mpr hsum
  have hflo := Nat.le_of_dvd (show 0<1+f by omega) hhit
  have helo := Nat.le_of_dvd (show 0<e+1 by omega) hediv
  have hbig : a+2 ≤ f := by omega
  have hleft := Nat.mul_le_mul_right e hbig
  have hright := Nat.mul_le_mul_left (a+2) helo
  have hone : 1≤a := ha
  nlinarith only [hfe,hm,hone,hleft,hright]

/-- On arbitrarily large primes in any specified class `1 mod D`, every
Type-I witness, if present, needs an arbitrarily large product `a*d`. -/
theorem prime_forces_large_product (D B cutoff : ℕ) (hD : 0<D) :
    ∃ p : ℕ, p.Prime ∧ cutoff<p ∧ p ≡ 1 [MOD D] ∧
      ∀ a d f : ℕ, 0<a → 0<d → f ∣ 5*a^2*d+1 → 5*a*d ∣ p+f → B<a*d := by
  let L := D*(5*B.factorial)
  have hL : 0<L := Nat.mul_pos hD (Nat.mul_pos (by decide) (Nat.factorial_pos B))
  obtain ⟨p,prime,large,one⟩ := Nat.exists_prime_gt_modEq_one cutoff hL.ne'
  refine ⟨p,prime,large,Nat.ModEq.of_dvd (Nat.dvd_mul_right D _) one,?_⟩
  intro a d f ha hd hfac hfit
  by_contra! small
  have hf := Nat.dvd_factorial (Nat.mul_pos ha hd) small
  have hm : 5*a*d ∣ 5*B.factorial := by
    simpa only [Nat.mul_assoc] using Nat.mul_dvd_mul_left 5 hf
  have hmL : 5*a*d ∣ L := Nat.dvd_trans hm (Nat.dvd_mul_left _ D)
  have eqn : (p+f)%(5*a*d) = (1+f)%(5*a*d) :=
    Nat.ModEq.add_right f (Nat.ModEq.of_dvd hmL one)
  apply cannot_fit_one ha hd hfac
  exact Nat.dvd_of_mod_eq_zero (eqn.symm.trans (Nat.mod_eq_zero_of_dvd hfit))

def registeredMasks : List (ℕ × ℕ) := [(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)]

def maskModulus : ℕ := 24086861635998217134566647194156270819875311486380

private theorem mask_data : registeredMasks.all (fun v =>
    decide (v.1 ∣ maskModulus ∧ 1<v.1) && v.2.testBit 1) = true := by decide +kernel

theorem masks_of_one {p : ℕ} (h : p ≡ 1 [MOD maskModulus]) :
    registeredMasks.all (fun v => v.2.testBit (p%v.1)) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨data,bit⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp mask_data v hv)
  obtain ⟨dvd,lt⟩ := of_decide_eq_true data
  have eqn : p%v.1 = 1%v.1 := Nat.ModEq.of_dvd dvd h
  simpa only [eqn,Nat.mod_eq_of_lt lt] using bit

theorem arbitrarily_large_masked_primes (B cutoff : ℕ) :
    ∃ p : ℕ, p.Prime ∧ cutoff<p ∧ p%278460=1 ∧
      registeredMasks.all (fun v => v.2.testBit (p%v.1)) = true ∧
      ∀ a d f : ℕ, 0<a → 0<d → f ∣ 5*a^2*d+1 → 5*a*d ∣ p+f → B<a*d := by
  obtain ⟨p,prime,large,one,hard⟩ := prime_forces_large_product maskModulus B cutoff (by decide)
  have eqn : p%278460=1%278460 := Nat.ModEq.of_dvd (by decide : 278460 ∣ maskModulus) one
  exact ⟨p,prime,large,by simpa using eqn,masks_of_one one,hard⟩

end SierpinskiFiniteFamilyObstruction
