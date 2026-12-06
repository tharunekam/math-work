import W51SponsorTrapProduct
import W51SponsorTrapEntropy
import W51EntropyScale
import Ruliology.CellularAutomata.Rule30GateTrapLift

/-! The published 18-column exclusion separates physical trace growth
from the sponsor's 16-column window automaton. -/
namespace W51.SponsorPhysicalEntropy

open Ruliology.CellularAutomata
open Rule30GateTrapWords (Reads)
open W51.SponsorTrapProduct (pattern words)

def samples (R : Nat → Bool) (s n : Nat) :=
  (List.range n).map (fun i => Rule30PeriodTwoSideways.u R (s+i))

theorem physical_inclusion (R : Nat → Bool) (t s n : Nat) (odd : t%2=1)
    (entered : Rule30GateTrap.win R t ∈ Rule30GateTrap.trap) (late : t≤2*s+1) :
    samples R s n ∈ words 0 n := by
  have length : (samples R s n).length=n := by simp [samples]
  have read : Reads (Rule30PeriodTwoSideways.u R) s (samples R s n) := by
    intro i h
    rw [length] at h
    simp [samples,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  have safe : ¬pattern <:+: samples R s n := by
    rintro ⟨pre,post,e⟩
    rw [←e,List.append_assoc] at read
    have drop := Rule30GateTrapWords.reads_drop read pre.length
    rw [List.drop_left] at drop
    have take := Rule30GateTrapWords.reads_take drop pattern.length
    rw [List.take_left] at take
    exact Rule30GateTrapLift.no_3535353_of_entry R odd entered (s+pre.length) (by omega) take
  have member := W51.SponsorTrapProduct.include_clean _ safe
    (Rule30GateTrap.trap_u_accepted_by_trapDfa R odd entered late n)
  rwa [length] at member

/-- Different sample words can come from different half-rows, entry epochs and offsets. -/
def Physical (n : Nat) (w : List Bool) := ∃ (R : Nat → Bool) (t s : Nat),
    t%2=1 ∧ Rule30GateTrap.win R t ∈ Rule30GateTrap.trap ∧ t≤2*s+1 ∧ w=samples R s n

theorem physical_upper (n : Nat) (L : List (List Bool)) (unique : L.Nodup)
    (physical : ∀ w∈L, Physical n w) :
    58386*L.length*76^n ≤ 1000000*83^n := by
  have contained : L ⊆ words 0 n := by
    intro w hw
    obtain ⟨R,t,s,odd,entered,late,rfl⟩ := physical w hw
    exact physical_inclusion R t s n odd entered late
  exact Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (unique.length_le_of_subset contained)))
    (W51.SponsorTrapProduct.constrained_count n)

theorem separated (n : Nat) (L : List (List Bool)) (unique : L.Nodup)
    (physical : ∀ w∈L, Physical n w) :
    58386*L.length*2660^n ≤ 1000000*(Rule30GateTrap.trapDfaWords 0 n).length*2656^n := by
  have upper := physical_upper n L unique physical
  have lower := W51.SponsorTrapEntropy.trap_word_count_lower n
  have p := Nat.mul_le_mul upper lower
  rw [show (2660:Nat)=76*35 by decide,show (2656:Nat)=83*32 by decide,
    Nat.mul_pow,Nat.mul_pow]
  calc 58386*L.length*(76^n*35^n) = (58386*L.length*76^n)*35^n := by ac_rfl
       _ ≤ (1000000*83^n)*((Rule30GateTrap.trapDfaWords 0 n).length*32^n) := p
       _ = _ := by ac_rfl

theorem halving (k n : Nat) (enough : 1888+461*k≤n) (L : List (List Bool))
    (unique : L.Nodup) (physical : ∀ w∈L, Physical n w) :
    2^k*L.length ≤ (Rule30GateTrap.trapDfaWords 0 n).length :=
  W51.EntropyScale.halving k n _ _ enough (separated n L unique physical)

#print axioms halving
#print axioms physical_inclusion
#print axioms physical_upper
#print axioms separated
end W51.SponsorPhysicalEntropy
