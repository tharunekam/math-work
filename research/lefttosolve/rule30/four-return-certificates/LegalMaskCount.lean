prelude
import ControlMonomials
import Init.Data.List.Lemmas
import Init.Data.Int.Pow

namespace Rule30MaskCount

open Rule30Control (Support legal)

def allMasks : Nat → List Support
  | 0 => [[]]
  | n+1 => (allMasks n).map (List.cons false) ++ (allMasks n).map (List.cons true)

def legalMasks : Nat → List Support
  | 0 => [[]]
  | 1 => [[false],[true]]
  | n+2 => (allMasks (n+1)).map (List.cons false) ++
      (legalMasks n).map (fun s => true::false::s)

theorem all_count (n : Nat) : (allMasks n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [allMasks,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

theorem all_members : ∀ (n : Nat) (s : Support), s∈allMasks n ↔ s.length=n
  | 0,s => by cases s <;> simp [allMasks]
  | _+1,[] => by simp [allMasks]
  | n+1,false::s => by simp [allMasks,all_members n s]
  | n+1,true::s => by simp [allMasks,all_members n s]

theorem legal_members : ∀ (n : Nat) (s : Support), s∈legalMasks n ↔ s.length=n ∧ legal s
  | 0,s => by cases s <;> simp [legalMasks,legal]
  | 1,[] => by simp [legalMasks]
  | 1,[b] => by cases b <;> simp [legalMasks,legal]
  | 1,a::b::s => by simp [legalMasks]
  | _+2,[] => by simp [legalMasks]
  | n+2,false::s => by simp [legalMasks,all_members,legal]
  | _+2,[true] => by simp [legalMasks]
  | _+2,true::true::s => by simp [legalMasks,legal]
  | n+2,true::false::s => by simp [legalMasks,legal_members n s,legal]

theorem legal_step (n : Nat) : (legalMasks (n+2)).length=2^(n+1)+(legalMasks n).length := by
  simp [legalMasks,all_count]

private theorem power_two_even (k : Nat) : 2^(2*k) = 4^k := by
  rw [Nat.pow_mul]

theorem legal_pair (k : Nat) :
    3*(legalMasks (2*k)).length=2*4^k+1 ∧
    3*(legalMasks (2*k+1)).length=2*(2*4^k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega]
    constructor
    · rw [legal_step,Nat.pow_succ,power_two_even,Nat.pow_succ]
      omega
    · rw [show 2*k+2+1=(2*k+1)+2 by omega,legal_step,Nat.pow_succ,Nat.pow_succ,power_two_even,Nat.pow_succ]
      omega

def degrees : Nat → Nat
  | 0 => 0
  | n+1 => degrees n + (legalMasks n).length

theorem total_pair (k : Nat) :
    3*degrees (2*k)+2 = 2*4^k+3*k ∧
    3*degrees (2*k+1)+1 = 4^(k+1)+3*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨e,o⟩ := legal_pair k
    have e' := (legal_pair (k+1)).1
    rw [show 2*(k+1)=2*k+2 by omega] at e' ⊢
    constructor
    · change 3*(degrees (2*k+1)+(legalMasks (2*k+1)).length)+2=_
      rw [Nat.pow_succ] at ih ⊢
      omega
    · change 3*(degrees (2*k+1)+(legalMasks (2*k+1)).length+(legalMasks (2*k+2)).length)+1=_
      rw [Nat.pow_succ] at ih e'
      rw [Nat.pow_succ,Nat.pow_succ]
      omega

#print axioms all_members
#print axioms legal_members
#print axioms legal_pair
#print axioms total_pair

end Rule30MaskCount
