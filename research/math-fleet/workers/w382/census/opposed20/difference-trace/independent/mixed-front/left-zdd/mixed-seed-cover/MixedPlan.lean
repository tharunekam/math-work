import MixedZddRoute

namespace FourTermInterval.LeftZdd
open Erdos142Interval90.WholeRight (Bank Safe survivorWords survivorMember)
open Erdos142Interval90.MixedFront (excluded)
open FourTermInterval.PositivePhysical (Reaches)

inductive Plan
  | empty
  | bank
  | cut (seed : Nat)
  | split (no yes : Plan)

def checkWith (test : Nat → Bool) : Plan → Nat → Nat → Nat → Bool
  | .empty,_,id,_ => decide (id=0)
  | .bank,fuel,id,base => scan survivorMember fuel id base
  | .cut seed,fuel,id,base => scan (containsSeed seed) fuel id base && test seed
  | .split _ _,0,_,_ => false
  | .split no yes,fuel+1,id,base =>
    decide (2≤id) && checkWith test no fuel (((entry id)>>>21)%2^21) base &&
      checkWith test yes fuel ((entry id)%2^21) (base+2^((entry id)>>>42))

abbrev Footprints := ∀ s, Free s 90 → 20 ≤ count s 45 45 → ∃ p, Reaches s p

def PhysicalClaim (fuel id base : Nat) : Prop :=
  ∀ (_ : Bank survivorWords), Footprints → All Safe fuel id base

theorem plan_sound_with {test : Nat → Bool}
    (safe : ∀ w, test w = true → Footprints → Safe w)
    (tree : Plan) (fuel id base : Nat) (verified : checkWith test tree fuel id base = true) :
    PhysicalClaim fuel id base := by
  intro bank foot
  induction tree generalizing fuel id base with
  | empty =>
    have z : id=0 := of_decide_eq_true verified
    subst id
    exact reject_all Safe fuel base
  | bank => exact bank_leaf bank (scan_sound _ fuel id base verified)
  | cut seed =>
    have both := Bool.and_eq_true_iff.mp verified
    exact monotone_seed (safe seed both.2 foot) (scan_sound _ fuel id base both.1)
  | split no yes left right =>
    cases fuel with
    | zero => simp [checkWith] at verified
    | succ fuel =>
      simp only [checkWith,Bool.and_eq_true,decide_eq_true_eq] at verified
      exact join_all verified.1.1 (left _ _ _ verified.1.2) (right _ _ _ verified.2)

def checkPlan (cap : Nat → Nat) := checkWith (excluded cap)

theorem plan_sound {cap : Nat → Nat} (oracle : GroupedMask.Oracle 23 cap)
    (tree : Plan) (fuel id base : Nat) (verified : checkPlan cap tree fuel id base = true) :
    PhysicalClaim fuel id base :=
  plan_sound_with (test := excluded cap)
    (fun _ cut foot s free held =>
      Erdos142Interval90.MixedFront.excluded_sound oracle cut free held (foot s free))
    tree fuel id base verified

theorem claim_empty (fuel base : Nat) : PhysicalClaim fuel 0 base :=
  fun _ _ => reject_all Safe fuel base

theorem claim_join {fuel id base : Nat} (inside : 2≤id)
    (lo : PhysicalClaim fuel (((entry id)>>>21)%2^21) base)
    (hi : PhysicalClaim fuel ((entry id)%2^21) (base+2^((entry id)>>>42))) :
    PhysicalClaim (fuel+1) id base :=
  fun bank foot => join_all inside (lo bank foot) (hi bank foot)

theorem word_from_all (all : PhysicalClaim 45 1494500 0) (bank : Bank survivorWords)
    (foot : ∀ s, Free s 90 → 20 ≤ count s 45 45 → ∃ p, Reaches s p)
    {w : Nat} (listed : member w=true) : Safe w := by
  simpa only [Nat.zero_add] using all bank foot w listed

#print axioms plan_sound
#print axioms word_from_all
end FourTermInterval.LeftZdd
