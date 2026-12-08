module

public import CertifiedRange
import Init.RCases

@[expose] public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits

private theorem wheel_ok {d : Nat} (w : d ∈ wheel) : 2 ≤ d ∧ keepDivisor d = true := by
  have h : wheel.all (fun q => decide (2 ≤ q) && keepDivisor q) = true := by decide +kernel
  have both := List.all_eq_true.mp h d w
  change (decide (2 ≤ d) && keepDivisor d) = true at both
  rw [Bool.and_eq_true] at both
  exact ⟨of_decide_eq_true both.1, both.2⟩

theorem no_small_factor {flags origin width qs j a : Nat} (large : 2 ≤ a) (lt : a < qs)
    (within : j ≤ width) (checks : (divisorsBelow qs).all (testPrime flags origin width) = true)
    (marked : flags.testBit j = true) : ¬ a ∣ origin+j := by
  intro divides
  by_cases has : ∃ d ∈ wheel, d ∣ a ∧ d ≠ a
  · obtain ⟨d,wd,da,_⟩ := has
    obtain ⟨pos,good⟩ := wheel_ok wd
    have le := Nat.le_of_dvd (by omega : 0<a) da
    have member : d ∈ divisorsBelow qs :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), good⟩
    exact no_tested_divisor (by omega) member within checks marked (Nat.dvd_trans da divides)
  · have good : keepDivisor a = true := by
      unfold keepDivisor
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨large,List.all_eq_true.mpr ?_⟩
      intro d wd
      by_cases eq : a = d
      · simp [eq]
      · have nz : a%d ≠ 0 := fun h => has ⟨d,wd, Nat.dvd_of_mod_eq_zero h, Ne.symm eq⟩
        simp [eq,nz]
    exact no_tested_divisor (by omega) (List.mem_filter.mpr ⟨List.mem_range.mpr lt,good⟩)
      within checks marked divides

theorem unit_factors {flags origin width qs j : Nat} (large : 3 ≤ origin)
    (cut : origin+width < qs^2) (within : j ≤ width)
    (checks : (divisorsBelow qs).all (testPrime flags origin width) = true)
    (marked : flags.testBit j = true) (a b : Nat) (eqn : a*b=origin+j) : a=1 ∨ b=1 := by
  by_cases az : a=0
  · simp [az] at eqn; omega
  by_cases bz : b=0
  · simp [bz] at eqn; omega
  by_cases au : a=1
  · exact Or.inl au
  by_cases bu : b=1
  · exact Or.inr bu
  have small : a < qs ∨ b < qs := by
    by_cases h : a < qs
    · exact Or.inl h
    by_cases k : b < qs
    · exact Or.inr k
    have le := Nat.mul_le_mul (Nat.le_of_not_gt h) (Nat.le_of_not_gt k)
    rw [Nat.pow_succ,Nat.pow_one] at cut
    omega
  exfalso
  rcases small with h | h
  · exact no_small_factor (by omega : 2≤a) h within checks marked ⟨b, eqn.symm⟩
  · exact no_small_factor (by omega : 2≤b) h within checks marked ⟨a,by simpa [Nat.mul_comm] using eqn.symm⟩

def CoreBounded (cap n : Nat) : Prop :=
  ∃ p s t : Nat, 2 ≤ p ∧ (∀ a b : Nat, a*b=p → a=1 ∨ b=1) ∧ p%2=1 ∧
    1<s ∧ 1<t ∧ ((Core.fibPair s).1%2=1 ∨ (Core.fibPair t).1%2=1) ∧
    (Core.fibPair s).1+(Core.fibPair t).1^2 ≤ cap ∧ p+(Core.fibPair s).1+(Core.fibPair t).1^2 = n

theorem from_certificate {cap n : Nat} (h : Certified cap n) : CoreBounded cap n := by
  obtain ⟨o,l,r,flags,qs,rows,lg,cut,checks,valid,cover,lo,hi⟩ := h
  have bd : l ≤ n-o ∧ n-o ≤ r := by omega
  obtain ⟨u,mem,ule,marked⟩ := witness_of_shiftedUnion (interval_bits (of_decide_eq_true cover) bd.1 bd.2)
  obtain ⟨⟨v,s,t⟩,inside,eq⟩ := List.mem_map.mp mem
  change v=u at eq
  subst v
  have row := List.all_eq_true.mp valid (u,s,t) inside
  change (Core.rowTest (u,s,t) && decide (u ≤ cap)) = true at row
  rw [Bool.and_eq_true] at row
  obtain ⟨hg,limit⟩ := row
  change decide (1<s ∧ 1<t ∧ ((Core.fibPair s).1%2=1 ∨ (Core.fibPair t).1%2=1) ∧
    (Core.fibPair s).1+(Core.fibPair t).1^2=u) = true at hg
  obtain ⟨hs,ht,par,value⟩ := of_decide_eq_true hg
  have bounded := of_decide_eq_true limit
  let p := o+(n-o-u)
  have factors : ∀ a b, a*b=p → a=1 ∨ b=1 := unit_factors lg cut (by omega) checks marked
  have pge : 3 ≤ p := by dsimp [p]; omega
  have odd : p%2=1 := by
    by_cases e : p%2=0
    · have eq2 := Nat.mod_add_div p 2
      have := factors 2 (p/2) (by omega)
      omega
    · omega
  exact ⟨p,s,t,by omega,factors,odd,hs,ht,par,by omega,by dsimp [p]; omega⟩

#print axioms no_small_factor
#print axioms unit_factors
#print axioms from_certificate
end A154258.SegmentedPrimeCover
