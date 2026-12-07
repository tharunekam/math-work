import LeftZddTable
import MixedFront
import SurvivorIndex

namespace FourTermInterval.LeftZdd
open Erdos142Interval90.WholeRight (Bank Safe survivorWords survivorMember survivorMember_mem)
open Erdos142Interval90.MixedFront (excluded bank_or_cuts)
open FourTermInterval.PositivePhysical (Reaches)

def scan (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0,id,base => if id=1 then p base else true
  | fuel+1,id,base => if id<2 then (if id=1 then p base else true) else
      let code := entry id
      scan p fuel ((code >>> 21)%2^21) base &&
        scan p fuel (code%2^21) (base+2^(code>>>42))

def Covered (p : Nat → Bool) (fuel id base : Nat) : Prop :=
  ∀ x, walk fuel id x = true → p (base+x) = true

theorem join {p : Nat → Bool} {fuel id base : Nat} (branch : 2 ≤ id)
    (no : Covered p fuel (((entry id) >>> 21)%2^21) base)
    (yes : Covered p fuel ((entry id)%2^21) (base+2^((entry id)>>>42))) :
    Covered p (fuel+1) id base := by
  intro x accepted
  let code := entry id
  let bit := 2^(code>>>42)
  have current : (if 2*bit ≤ x then false else if bit ≤ x then
      walk fuel (code%2^21) (x-bit) else walk fuel ((code >>> 21)%2^21) x) = true := by
    simpa only [walk,if_neg (Nat.not_lt.mpr branch),code,bit] using accepted
  by_cases high : 2*bit ≤ x
  · simp [high] at current
  · by_cases on : bit ≤ x
    · have h := yes (x-bit) (by simpa only [if_neg high,if_pos on] using current)
      have eq : base+bit+(x-bit)=base+x := by omega
      simpa only [←eq,code,bit] using h
    · exact no x (by simpa only [if_neg high,if_neg on] using current)

theorem scan_sound (p : Nat → Bool) (fuel id base : Nat)
    (check : scan p fuel id base = true) : Covered p fuel id base := by
  induction fuel generalizing id base with
  | zero =>
    intro x h
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true (show decide (id=1 ∧ x=0) = true from h)
    simpa only [scan,if_pos rfl,Nat.add_zero] using check
  | succ fuel ih =>
    by_cases terminal : id<2
    · intro x h
      have hit : id=1 ∧ x=0 := of_decide_eq_true (by simpa only [walk,if_pos terminal] using h)
      obtain ⟨rfl,rfl⟩ := hit
      simpa only [scan,if_pos terminal,if_pos rfl,Nat.add_zero] using check
    · simp only [scan,if_neg terminal,Bool.and_eq_true] at check
      exact join (Nat.le_of_not_gt terminal) (ih _ _ check.1) (ih _ _ check.2)

def route (cap : Nat → Nat) (left : Nat) : Bool :=
  survivorMember left || excluded cap left

theorem member_or_cut {cap : Nat → Nat} {left : Nat} (h : route cap left = true) :
    left ∈ survivorWords ∨ excluded cap left = true := by
  rcases Bool.or_eq_true.mp h with a | b
  · exact Or.inl (survivorMember_mem a)
  · exact Or.inr b

theorem physical_safe {cap : Nat → Nat} (oracle : GroupedMask.Oracle 23 cap)
    (bank : Bank survivorWords) (all : Covered (route cap) 45 1494500 0)
    (foot : ∀ s, Free s 90 → 20 ≤ count s 45 45 → ∃ p, Reaches s p)
    {left : Nat} (inZdd : member left = true) : Safe left := by
  have checked : route cap left = true := by simpa only [Nat.zero_add] using all left inZdd
  exact bank_or_cuts oracle bank (member_or_cut checked) foot

#print axioms physical_safe
end FourTermInterval.LeftZdd
