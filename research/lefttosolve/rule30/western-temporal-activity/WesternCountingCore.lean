prelude
import CoreWindowCharging
import WesternPairOrbit
import PairTransfer

namespace Rule30WesternCountingCore

open Rule30SharpFlipTransfer (Orbit Law tick bit flips)
open Rule30PairTransfer (pairs)
open Rule30WindowSum (total)

private def fallAt (x : Orbit) (a : Nat) (w : Int) (t : Nat) :=
  x (a+t) (w-1) && x (a+t) w

private def flipAt (x : Orbit) (a : Nat) (z : Int) (t : Nat) :=
  x (a+t) z ^^ x (a+t+1) z

private theorem pair_sum (x : Orbit) (a n : Nat) (w : Int) :
    total (fun t=>if fallAt x a w t then 1 else 0) n=pairs x a w n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun u=>u+bit (fallAt x a w n)) ih

private theorem flip_sum (x : Orbit) (a n : Nat) (z : Int) :
    total (fun t=>if flipAt x a z t then 1 else 0) n=flips x a z n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun u=>u+bit (flipAt x a z n)) ih

private theorem changed (b c : Bool) (d : b≠c) : (b ^^ c)=true := by
  cases b <;> cases c <;> simp_all

/-- A factor linear in the spatial displacement for any odd distance. -/
theorem odd_transfer (x : Orbit) (law : Law x) (a n j : Nat) (z : Int) :
    flips x a (z-((2*j+1:Nat):Int)) n ≤ (2*j+2)*flips x a z (n+2*j+1)+1 := by
  let w:=z-((2*j+1:Nat):Int)
  have cov (t : Nat) (ht : t<n) (p : fallAt x a w t=true) :
      ∃ s, s<n+2*j+1 ∧ flipAt x a z s=true ∧ t≤s ∧ s<t+2*(j+1) := by
    obtain ⟨l,b⟩ : x (a+t) (w-1)=true ∧ x (a+t) w=true := by simpa [fallAt] using p
    have left : w-1=z-((2*j+2:Nat):Int) := by dsimp [w]; omega
    rw [left] at l
    obtain ⟨i,lim,change⟩:=Rule30WestPair.pair_forces_flip x law (a+t) j z b l
    refine ⟨t+i,by omega,?_,by omega,by omega⟩
    apply changed
    simpa only [Nat.add_assoc] using change
  have gap (t : Nat) (_ : t+1<n) (p : fallAt x a w t=true) : fallAt x a w (t+1)=false := by
    obtain ⟨l,b⟩ : x (a+t) (w-1)=true ∧ x (a+t) w=true := by simpa [fallAt] using p
    have e:=law (a+t) w
    rw [l,b] at e
    have stop : x (a+t+1) w=false := e
    simp [fallAt,show a+(t+1)=a+t+1 by omega,stop]
  have h:=Rule30WindowSum.separated_forward (fallAt x a w) (flipAt x a z) n (n+2*j+1) (j+1) cov gap
  rw [pair_sum,flip_sum] at h
  have twice:=Nat.mul_le_mul_left 2 h
  rw [←Nat.mul_assoc,show 2*(j+1)=2*j+2 by omega] at twice
  have count:=Rule30PairTransfer.exact_flip_count x law a n w
  have last : bit (x (a+n) w)≤1 := by cases x (a+n) w <;> decide
  change flips x a w n ≤ (2*j+2)*flips x a z (n+2*j+1)+1
  omega

end Rule30WesternCountingCore
#print axioms Rule30WesternCountingCore.odd_transfer
