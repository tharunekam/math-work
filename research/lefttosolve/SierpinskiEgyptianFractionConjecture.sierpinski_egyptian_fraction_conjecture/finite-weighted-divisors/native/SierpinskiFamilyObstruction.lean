import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic

/-! The finite type-I certificate method has no bounded-width extension to all
primes in the base progression surviving the registered twenty-five masks. -/

namespace SierpinskiFamilyObstruction

/-- Residue masks in the exact order of the registered reduction. -/
def masks : List (Nat × Nat) := [(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)]

private theorem masks_at_one :
    masks.all (fun t => decide (1 < t.1 ∧ t.1 ≤ 127) && t.2.testBit 1) = true := by
  decide +kernel

/-- At residue one, both complementary factors would be at least 5ad−1. -/
theorem unit_obstruction {a d f : Nat} (ha : 0 < a) (hd : 0 < d)
    (factor : f ∣ 5*a^2*d+1) : ¬ 5*a*d ∣ 1+f := by
  intro hit
  let m := 5*a*d
  change m ∣ 1+f at hit
  obtain ⟨g, hg⟩ := factor
  have identity : a*m+1 = f*g := by
    simpa only [m, pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hg
  have five : 5*a ≤ m := by
    simpa [m] using Nat.mul_le_mul_left (5*a) (show 1 ≤ d by omega)
  have complement : m ∣ g+1 := by
    apply (Nat.dvd_add_right (Nat.dvd_mul_left m a)).mp
    have eqn : a*m+(g+1) = (1+f)*g := by nlinarith only [identity]
    rw [eqn]
    exact dvd_mul_of_dvd_left hit g
  have lowF := Nat.le_of_dvd (by omega : 0 < 1+f) hit
  have lowG := Nat.le_of_dvd (by omega : 0 < g+1) complement
  have lower := Nat.mul_le_mul (by omega : a+1 ≤ f) (by omega : m-1 ≤ g)
  have predEq : (m-1)+1 = m := by omega
  have multEq : a*(m-1)+a = a*m := by
    calc
      a*(m-1)+a = a*((m-1)+1) := by ring
      _ = a*m := by rw [predEq]
  have gap : a+2 < m := by omega
  nlinarith only [identity, lower, multEq, predEq, gap]

/-- Any prescribed bound on 5ad already excludes infinitely many primes. -/
theorem arbitrarily_large_primes_avoid_bounded_width (width threshold : Nat) :
    ∃ p : Nat, p.Prime ∧ threshold < p ∧ p%278460=1 ∧
      masks.all (fun t => t.2.testBit (p%t.1)) = true ∧
      ∀ a d f : Nat, 0 < a → 0 < d → 5*a*d ≤ width →
        f ∣ 5*a^2*d+1 → ¬ 5*a*d ∣ p+f := by
  let limit := max 278460 width
  obtain ⟨p, hp, large, congruence⟩ :=
    Nat.exists_prime_gt_modEq_one threshold (Nat.factorial_pos limit).ne'
  have localCongruence (n : Nat) (pos : 0 < n) (small : n ≤ limit) : Nat.ModEq n p 1 :=
    congruence.of_dvd (Nat.dvd_factorial pos small)
  have remainder (n : Nat) (hn : 1 < n) (small : n ≤ limit) : p%n=1 := by
    have eqn : p%n=1%n := localCongruence n (by omega) small
    simpa only [Nat.mod_eq_of_lt hn] using eqn
  have baseBound : 278460 ≤ limit := le_max_left _ _
  refine ⟨p,hp,large,remainder 278460 (by decide) baseBound,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro t mem
    have check := List.all_eq_true.mp masks_at_one t mem
    obtain ⟨bounds,yes⟩ := (Bool.and_eq_true _ _).mp check
    obtain ⟨lo,hi⟩ := of_decide_eq_true bounds
    rwa [remainder t.1 lo (by omega)]
  · intro a d f ha hd small factor hit
    have pos : 0 < 5*a*d := by positivity
    have localEq := localCongruence (5*a*d) pos (le_trans small (le_max_right _ _))
    have shifted : Nat.ModEq (5*a*d) (p+f) (1+f) := localEq.add_right f
    exact unit_obstruction ha hd factor ((shifted.dvd_iff (dvd_refl _)).mp hit)

#print axioms unit_obstruction
#print axioms arbitrarily_large_primes_avoid_bounded_width

end SierpinskiFamilyObstruction
