import PackedRup
import Std.Sat.CNF

namespace Green17PackedRup
open Std.Sat

def code (lit : Nat × Bool) : Nat := 2*lit.1 + if lit.2 then 1 else 0

def truth (f : Nat → Bool) (k : Nat) : Bool := f (k/2) == decide (k%2=1)

theorem truth_code (f : Nat → Bool) (lit : Nat × Bool) :
    truth f (code lit) = (f lit.1 == lit.2) := by
  obtain ⟨i,b⟩ := lit
  cases b <;> simp [truth,code] <;> congr 2 <;> omega

theorem truth_opposite (f : Nat → Bool) (k : Nat) (yes : truth f k=true) :
    truth f (opposite k)=false := by
  have mod : k%2=0 ∨ k%2=1 := by omega
  rcases mod with e | o
  · have m : (k+1)%2=1 := by omega
    have q : (k+1)/2=k/2 := by omega
    cases bit : f (k/2) <;> simp_all [truth,opposite]
  · have m : (k-1)%2=0 := by omega
    have q : (k-1)/2=k/2 := by omega
    have ne : k%2≠0 := by omega
    cases bit : f (k/2) <;> simp_all [truth,opposite]

def mask : CNF.Clause Nat → Nat
  | [] => 0
  | x::xs => 2^(code x) ||| mask xs

theorem mask_iff (f : Nat → Bool) (c : CNF.Clause Nat) : Satisfied (truth f) (mask c) ↔ c.eval f=true := by
  induction c with
  | nil => simp [Satisfied,mask]
  | cons x xs ih =>
    constructor
    · rintro ⟨j,member,yes⟩
      rw [mask,Nat.testBit_or,Bool.or_eq_true] at member
      rw [CNF.Clause.eval_cons,Bool.or_eq_true]
      rcases member with here | there
      · rw [Nat.testBit_two_pow] at here
        have e : code x=j := of_decide_eq_true here
        left
        rw [←e,truth_code] at yes
        exact yes
      · exact Or.inr (ih.mp ⟨j,there,yes⟩)
    · intro sat
      rw [CNF.Clause.eval_cons,Bool.or_eq_true] at sat
      rcases sat with atx | rest
      · refine ⟨code x,?_,by rwa [truth_code]⟩
        simp [mask]
      · obtain ⟨j,mem,yes⟩ := ih.mpr rest
        exact ⟨j,by simp [mask,mem],yes⟩

theorem clause_rule (f : Nat → Bool) (target : CNF.Clause Nat) (inputs : List (CNF.Clause Nat))
    (valid : ∀ c∈inputs,c.eval f=true) (checked : run (mask target) (inputs.map mask)=true) :
    target.eval f=true := by
  apply (mask_iff f target).mp
  apply justified (truth f) (truth_opposite f) (mask target) (inputs.map mask) _ checked
  intro r hr
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp hr
  exact (mask_iff f c).mpr (valid c h)

#print axioms truth_opposite
#print axioms clause_rule
end Green17PackedRup
