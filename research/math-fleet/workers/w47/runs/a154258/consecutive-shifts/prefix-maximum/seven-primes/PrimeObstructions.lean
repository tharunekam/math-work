module
prelude
public import ArithmeticCore
public import SevenPrimeWindows
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.PrimeObstructions
open SunA154258.HardRectangle SunA154258.ConsecutiveShifts.SevenPrimeWindows

theorem distinct_primes : ([5,11,17,47,53,59,83] : List Nat).Nodup := by decide +kernel

theorem primes_in_block (p : Nat) (h : p ∈ [5,11,17,47,53,59,83]) : OddPrime p := by
  have all : [5,11,17,47,53,59,83].all primeCheck = true := by decide +kernel
  exact (primeCheck_iff p).mp (List.all_eq_true.mp all p h)

theorem prime_block (n : Nat) (lo : 7 ≤ n) (hi : n ≤ 133) :
    ∃ p s t, p ∈ [5,11,17,47,53,59,83] ∧ OddPrime p ∧ 2 ≤ s ∧ 2 ≤ t ∧
    (fastFib s % 2 = 1 ∨ fastFib t % 2 = 1) ∧ n = p+fastFib s+(fastFib t)^2 := by
  let j : Fin 127 := ⟨n-7,by omega⟩
  obtain ⟨p,s,t,⟨d,mem,eq⟩,hs,ht,par,row⟩ := actual127 j
  subst p
  have named : (5+d) ∈ [5,11,17,47,53,59,83] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    omega
  have e : 7+j.val=n := by dsimp [j]; omega
  exact ⟨5+d,s,t,named,primes_in_block _ named,hs,ht,par,e ▸ row⟩

theorem only_surviving_pattern (c : Constraint) (hc : c ∈ constraints) (p : Nat)
    (each : ∀ d ∈ c.offsets, OddPrime (p+d)) :
    p=5 ∧ c.offsets=[0,6,12,42,48,54,78] := by
  have hp := all_base_restrictions c hc p each
  have table : constraints.all (fun x =>
    (x.possibleBases == []) || (x.possibleBases == [5] && x.offsets == [0,6,12,42,48,54,78])) = true := by decide +kernel
  have h := List.all_eq_true.mp table c hc
  simp only [Bool.or_eq_true_iff, Bool.and_eq_true_iff,beq_iff_eq] at h
  rcases h with none | ⟨base,off⟩
  · simp [none] at hp
  · exact ⟨by simpa only [base,List.mem_cons,List.not_mem_nil,or_false] using hp,off⟩

#print axioms only_surviving_pattern
#print axioms prime_block
#print axioms all_base_restrictions
end SunA154258.ConsecutiveShifts.PrimeObstructions
