import WindowCharging
import WesternPairOrbit
import PairTransfer

namespace Rule30WesternCounting
open Rule30SharpFlipTransfer (Orbit Law bit flips)
open Rule30PairTransfer (pairs)

private def falls (x : Orbit) (a : Nat) (z : Int) (n : Nat) :=
  (Finset.range n).filter (fun t=>x (a+t) (z-1)=true ∧ x (a+t) z=true)

private def changes (x : Orbit) (a : Nat) (z : Int) (n : Nat) :=
  (Finset.range n).filter (fun t=>x (a+t) z≠x (a+t+1) z)

private theorem add_count (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    ((Finset.range (n+1)).filter p).card =
      ((Finset.range n).filter p).card + (if p n then 1 else 0) := by
  classical
  by_cases h : p n <;> simp [Finset.range_add_one,Finset.filter_insert,h]

private theorem pair_bit : ∀ a b : Bool,
    (if a=true ∧ b=true then 1 else 0)=bit (a && b) := by decide

private theorem change_bit : ∀ a b : Bool,
    (if a≠b then 1 else 0)=bit (a ^^ b) := by decide

private theorem size_falls (x : Orbit) (a : Nat) (z : Int) (n : Nat) :
    (falls x a z n).card=pairs x a z n := by
  induction n with
  | zero => simp [falls,pairs]
  | succ n ih =>
    unfold falls at ih ⊢
    simpa only [add_count,ih,pair_bit,pairs]

private theorem size_changes (x : Orbit) (a : Nat) (z : Int) (n : Nat) :
    (changes x a z n).card=flips x a z n := by
  induction n with
  | zero => simp [changes,flips]
  | succ n ih =>
    unfold changes at ih ⊢
    simpa only [add_count,ih,change_bit,flips]

/-- Linear loss for any odd spatial offset. The finite lookahead is exactly
the even forcing horizon established by the western-pair theorem. -/
theorem odd_transfer (x : Orbit) (law : Law x) (a n j : Nat) (z : Int) :
    flips x a (z-((2*j+1:Nat):Int)) n ≤ (2*j+2)*flips x a z (n+2*j+1)+1 := by
  let w:=z-((2*j+1:Nat):Int)
  let marks:=falls x a w n
  let events:=changes x a z (n+2*j+1)
  have cover (t : Nat) (ht : t∈marks) : ∃ s∈events, t≤s ∧ s<t+2*(j+1) := by
    have f:=Finset.mem_filter.mp ht
    have tn:=Finset.mem_range.mp f.1
    have even : x (a+t) (z-((2*j+2:Nat):Int))=true := by
      have e:=f.2.1
      change x (a+t) (w-1)=true at e
      rwa [show w-1=z-((2*j+2:Nat):Int) by dsimp [w]; omega] at e
    obtain ⟨i,hi,change⟩:=Rule30WestPair.pair_forces_flip x law (a+t) j z f.2.2 even
    refine ⟨t+i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,by omega,by omega⟩
    change x (a+(t+i)) z≠x (a+(t+i)+1) z
    simpa only [Nat.add_assoc] using change
  have separate (t : Nat) (ht : t∈marks) : t+1∉marks := by
    intro later
    have f:=Finset.mem_filter.mp ht
    have g:=Finset.mem_filter.mp later
    have e:=law (a+t) w
    rw [f.2.1,f.2.2] at e
    have next : x (a+t+1) w=true := g.2.2
    simpa [e,Rule30SharpFlipTransfer.tick] using next
  have measured:=Rule30WindowCharging.separated_forward marks events (j+1) cover separate
  change (falls x a w n).card ≤ (j+1)*(changes x a z (n+2*j+1)).card at measured
  rw [size_falls,size_changes] at measured
  have scale : 2 * pairs x a w n ≤ (2*j+2)*flips x a z (n+2*j+1) := by
    have b:=Nat.mul_le_mul_left 2 measured
    rwa [←Nat.mul_assoc,show 2*(j+1)=2*j+2 by omega] at b
  have f:=Rule30PairTransfer.exact_flip_count x law a n w
  have last : bit (x (a+n) w)≤1 := by cases x (a+n) w <;> decide
  change flips x a w n ≤ (2*j+2)*flips x a z (n+2*j+1)+1
  omega

end Rule30WesternCounting
#print axioms Rule30WesternCounting.odd_transfer
