import Ruliology.CellularAutomata.Rule30GateTrap

/-! An integer lower bound for the number of words in the sponsor's
sixteen-column gate automaton, valid at every length. -/
namespace W51.SponsorTrapEntropy

open Ruliology.CellularAutomata.Rule30GateTrap (trapDfaStep trapDfaWords)

def weight (q : Nat) : Nat := (#[10000,8193,2769,6418,2563,3035,4471,2810,3327,2338,2563,3080,2133,1514,2810,1862,1659,3080,2041,1819,1862,1514,2238,1429,565,2041,1659,2453,1567,619,2238,1819,2689,1717,678,1429,1085,1882,744,1567,1189,2063,815,1717,1304,1177,1085,893,1290,1189,979,1414,1304,1074,1550,1429,1177,1699,1567,1290,1862,1717,1414,2041,1882,1550,2063,1699,1177,1862,1290,2041,1414,1550,1699] : Array Nat).getD q 0

private def child (q : Nat) (b : Bool) (value : Nat → Nat) : Nat :=
  match trapDfaStep q b with
  | none => 0
  | some r => value r

private def closed (q : Nat) (b : Bool) : Bool :=
  match trapDfaStep q b with
  | none => true
  | some r => decide (r<75)

private theorem local_certificate : ∀ i : Fin 75,
    closed i false && closed i true && decide (weight i ≤ 10000) &&
    decide (35*weight i ≤ 32*(child i false weight + child i true weight)) := by
  decide +kernel

private theorem next_lt (q : Nat) (hq : q<75) (b : Bool) {r : Nat}
    (step : trapDfaStep q b=some r) : r<75 := by
  have h := local_certificate ⟨q,hq⟩
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  have c : closed q b=true := by cases b <;> first | exact h.1.1.1 | exact h.1.1.2
  simpa [closed,step] using c

theorem lower (n q : Nat) (hq : q<75) :
    weight q * 35^n ≤ 10000*(trapDfaWords q n).length*32^n := by
  induction n generalizing q with
  | zero =>
    have h := local_certificate ⟨q,hq⟩
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    simpa [trapDfaWords] using h.1.2
  | succ n ih =>
    let count := fun r => (trapDfaWords r n).length
    have childBound (b : Bool) :
        child q b weight *35^n ≤ 10000*child q b count*32^n := by
      cases e : trapDfaStep q b with
      | none => simp [child,e]
      | some j => simpa only [child,e,count] using ih j (next_lt q hq b e)
    have add := Nat.add_le_add (childBound false) (childBound true)
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.mul_add] at add
    have h := local_certificate ⟨q,hq⟩
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    have len : (trapDfaWords q (n+1)).length = child q false count + child q true count := by
      simp only [trapDfaWords,List.length_append]
      congr 1 <;> cases e : trapDfaStep q _ <;> simp [child,e,count]
    rw [len,Nat.pow_succ,Nat.pow_succ]
    calc weight q * (35 ^ n * 35) = (35*weight q)*35^n := by ac_rfl
         _ ≤ (32*(child q false weight+child q true weight))*35^n :=
             Nat.mul_le_mul_right _ h.2
         _ = 32*((child q false weight+child q true weight)*35^n) := by ac_rfl
         _ ≤ 32*(10000*(child q false count+child q true count)*32^n) :=
             Nat.mul_le_mul_left 32 add
         _ = _ := by ac_rfl

theorem trap_word_count_lower (n : Nat) :
    35^n ≤ (trapDfaWords 0 n).length*32^n := by
  have h := lower n 0 (by decide)
  have start : weight 0 = 10000 := by decide +kernel
  rw [start,Nat.mul_assoc] at h
  omega

#print axioms lower
#print axioms trap_word_count_lower
end W51.SponsorTrapEntropy
