import RingCrossCount
import Mathlib.Tactic.LinearCombination

namespace Erdos132.RegularRingRotation

open Finset Erdos132.RingPhase Erdos132.RingCrossCount
open scoped Classical

private theorem root_power {n L : ℕ} (u : rootsOfUnity n ℂ) (divides : n ∣ L) :
    ((u : ℂˣ) : ℂ)^L = 1 := by
  obtain ⟨k,rfl⟩ := divides
  have hp : (u : ℂˣ)^n = 1 := (mem_rootsOfUnity n (u : ℂˣ)).mp u.property
  have hc := congrArg (fun x : ℂˣ => (x : ℂ)) hp
  have e : ((u : ℂˣ) : ℂ)^n = 1 := by simpa using hc
  simp [pow_mul,e]

private theorem direction_power {n m : ℕ} (p : Pair n m) (t : ℂ) :
    (direction t p)^(n.lcm m) = t^(n.lcm m) := by
  simp only [direction,angle,Units.val_div_eq_div_val]
  rw [mul_pow,div_pow,root_power p.1 (Nat.dvd_lcm_left n m),
    root_power p.2 (Nat.dvd_lcm_right n m)]
  simp

/-- A relative rotation outside the 2*lcm(n,m) exceptional directions
separates each phase from its reflection. Equal cross-chords then give
the same angular quotient. -/
theorem same_direction {n m : ℕ} [NeZero n] [NeZero m] {t : ℂ}
    (ht : ‖t‖ = 1) (generic : t^(2*n.lcm m) ≠ 1) {r : ℝ} (rpos : r ≠ 0)
    (p q : Pair n m) (same : chordSq r (direction t p) = chordSq r (direction t q)) :
    direction t p = direction t q := by
  have up := unit_direction ht p
  have uq := unit_direction ht q
  rcases equal_chords rpos up uq same with equal|⟨re,im⟩
  · exact equal
  · exfalso
    apply generic
    have product : direction t p * direction t q = 1 := by
      apply Complex.ext
      · rw [Complex.mul_re,Complex.one_re,re,im]
        nlinarith only [uq]
      · rw [Complex.mul_im,Complex.one_im,re,im]
        ring
    calc
      t^(2*n.lcm m) = t^(n.lcm m)*t^(n.lcm m) := by rw [two_mul,pow_add]
      _ = (direction t p*direction t q)^(n.lcm m) := by
          rw [mul_pow,direction_power,direction_power]
      _ = 1 := by simp [product]

theorem generic_fiber {n m : ℕ} [NeZero n] [NeZero m] (S : Finset (Pair n m))
    {t : ℂ} (ht : ‖t‖ = 1) (generic : t^(2*n.lcm m) ≠ 1) {r d : ℝ} (rpos : r ≠ 0)
    (same : ∀ p ∈ S, chordSq r (direction t p) = d) : S.card ≤ n.gcd m := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨q,hq⟩ := h
    have eq : S.filter (fun p => direction t p = direction t q) = S := by
      apply filter_eq_self.mpr
      intro p hp
      exact same_direction ht generic rpos p q ((same p hp).trans (same q hq).symm)
    have tn : t ≠ 0 := by intro e; simp [e] at ht
    simpa only [eq] using one_direction S tn (direction t q)
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- The generic phase turns cross counts into a cardinality bound for all
pairs of orders, including equal orders and all divisible pairs. -/
theorem generic_budget {n m R I : ℕ} (mn : m ≤ n) (pos : 0 < m)
    (capacity : n*m ≤ n.gcd m*(R+I)) (inside : 2*I ≤ m) :
    2*n ≤ 2*R+m ∧ n+m ≤ 4*R := by
  have small := Nat.le_of_dvd pos (Nat.gcd_dvd_right n m)
  have count := capacity.trans (Nat.mul_le_mul_right (R+I) small)
  rw [Nat.mul_comm n m] at count
  have out := Nat.le_of_mul_le_mul_left count pos
  omega

end Erdos132.RegularRingRotation
#print axioms Erdos132.RegularRingRotation.same_direction
#print axioms Erdos132.RegularRingRotation.generic_fiber
#print axioms Erdos132.RegularRingRotation.generic_budget
