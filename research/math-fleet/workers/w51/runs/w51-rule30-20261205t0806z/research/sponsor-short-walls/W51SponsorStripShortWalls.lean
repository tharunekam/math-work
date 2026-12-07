import W51SponsorStripWarmup
import W51SponsorStripThreeClassification
import Ruliology.CellularAutomata.Rule30Ether

/-! The spatial-seven, temporal-four ether in the sponsor's Rule30Ether
supplies repeated wall observations with incompatible right neighbors.
A doubled alternating wall therefore rules out every positive period
multiplier for the original two-letter wall. -/
namespace W51.SponsorStripShortWalls

open Ruliology.CellularAutomata
open Rule30StripCertificates (stripCert)
open Rule30LongRunTails (tailOK)
open Rule30Ether (ether ether_congr ether_rule ether_period aligned aligned_spec wordAt)
open W51.SponsorStripTorus (Background repeatWord two_backgrounds_all_powers)
open W51.SponsorStripWarmup (replicated power_eq power_search_iff cert_eq_tail)

def fourWord (q : Nat) : List Bool := [q.testBit 0,q.testBit 1,q.testBit 2,q.testBit 3]

private def background (q x s : Nat) (alignedAt : aligned (fourWord q) x s=true) : Background (fourWord q) where
  bit t j := ether (x+j) (t+s)
  step t j := by
    have orbit := ether_rule (x+(j+1)) (t+s)
    have before : ether (x+(j+1)+6) (t+s)=ether (x+j) (t+s) := ether_congr (by omega) rfl
    rw [before] at orbit
    change ether (x+(j+1)) (t+1+s)=_
    rw [show t+1+s=t+s+1 by omega]
    exact orbit
  period t j := by
    change ether (x+j) (t+4+s)=ether (x+j) (t+s)
    rw [show t+4+s=t+s+4 by omega]
    exact ether_period (x+j) (t+s)
  wall t ht := by
    change ether (x+0) (t+s)=(fourWord q).getD t false
    simpa only [Nat.add_zero,wordAt,Nat.mod_eq_of_lt (show t<4 from ht)] using aligned_spec alignedAt t

private structure Collision where
  firstColumn : Nat
  firstPhase : Nat
  secondColumn : Nat
  secondPhase : Nat
  whitePhase : Nat

private def table : List Collision :=
  [⟨0,0,0,0,0⟩,
   ⟨5,3,6,3,3⟩,
   ⟨5,2,6,2,0⟩,
   ⟨0,2,1,1,2⟩,
   ⟨5,1,6,1,1⟩,
   ⟨3,1,3,3,1⟩,
   ⟨0,1,1,0,3⟩,
   ⟨0,0,0,0,0⟩,
   ⟨5,0,6,0,2⟩,
   ⟨0,3,1,2,1⟩,
   ⟨3,0,3,2,0⟩,
   ⟨0,0,0,0,0⟩,
   ⟨0,0,1,3,0⟩,
   ⟨0,0,0,0,0⟩,
   ⟨0,0,0,0,0⟩,
   ⟨0,0,0,0,0⟩]

private def atCode (q : Nat) := table.getD q (Collision.mk 0 0 0 0 0)

def obstructedFour (q : Nat) := [1,2,3,4,5,6,8,9,10,12].contains q

private theorem exact_ether_collisions :
    ∀ q : Fin 16, obstructedFour q.val=true →
      let a := atCode q.val
      aligned (fourWord q.val) a.firstColumn a.firstPhase=true ∧
      aligned (fourWord q.val) a.secondColumn a.secondPhase=true ∧
      a.whitePhase<4 ∧ (fourWord q.val).getD a.whitePhase false=false ∧
      ether (a.firstColumn+1) (a.whitePhase+a.firstPhase) ≠
        ether (a.secondColumn+1) (a.whitePhase+a.secondPhase) := by decide +kernel

/-- Ten four-letter walls receive conflicting neighbors from the original
sponsor ether itself. The conclusion is independent of width, number of
warmup periods, and positive period multiplier. -/
theorem ether_four_obstruction (q : Nat) (small : q<16) (has : obstructedFour q=true)
    (n K m : Nat) (positive : 0<K) : stripCert (repeatWord (fourWord q) (n+1)) K m=false := by
  obtain ⟨first,second,below,white,different⟩ := exact_ether_collisions ⟨q,small⟩ has
  let a := atCode q
  exact two_backgrounds_all_powers (background q a.firstColumn a.firstPhase first)
    (background q a.secondColumn a.secondPhase second) a.whitePhase below white different n K m positive

/-- If one positive word power fails at every warmup, every positive power
fails at every warmup. The candidate width stays fixed. -/
theorem obstruction_descends {w : List Bool} (r K : Nat)
    (blocked : ∀ m, stripCert (replicated w (r+1)) K m=false) (n m : Nat) :
    stripCert (replicated w (n+1)) K m=false := by
  cases test : stripCert (replicated w (n+1)) K m with
  | false => rfl
  | true =>
    obtain ⟨z,pass⟩ := (power_search_iff w r K).mpr ((power_search_iff w n K).mp ⟨m,test⟩)
    rw [blocked z] at pass
    contradiction

/-- The two temporal phases of the ether at the same alternating column
already exclude all tests for an alternating two-letter wall, including
tests whose chosen positive multiplier is odd. -/
theorem alternating_obstruction (a : Bool) (n K m : Nat) (positive : 0<K) :
    stripCert (replicated [a,!a] (n+1)) K m=false := by
  apply obstruction_descends 1 K _ n m
  intro z
  cases a with
  | false => exact ether_four_obstruction 10 (by decide) (by decide) 0 K z positive
  | true => exact ether_four_obstruction 5 (by decide) (by decide) 0 K z positive

private theorem same_repeat (w : List Bool) (n : Nat) : replicated w n=repeatWord w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [replicated,List.replicate_succ,List.flatten_cons,repeatWord] using congrArg (fun tail : List Bool => w++tail) ih

/-- Complete answer for the original width-K cyclic strip test on a
two-letter wall. Only two black letters pass. -/
theorem two_letter_cyclic_test (a b : Bool) (n K m : Nat) (positive : 0<K) :
    stripCert (replicated [a,b] (n+1)) K m=(a&&b) := by
  cases a <;> cases b
  · rw [same_repeat]
    exact W51.SponsorStripThreeClassification.no_white_cycle_certificate 2 n K m (by decide) positive
  · exact alternating_obstruction false n K m positive
  · exact alternating_obstruction true n K m positive
  · rw [power_eq,cert_eq_tail]
    rfl

#print axioms ether_four_obstruction
#print axioms obstruction_descends
#print axioms alternating_obstruction
#print axioms two_letter_cyclic_test
end W51.SponsorStripShortWalls
