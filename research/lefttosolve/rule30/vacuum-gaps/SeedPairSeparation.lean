prelude
import PackedOrbit
import PairSeparation

/-! The exact moving-frame column pairs of the one-black-cell Rule 30 orbit
separate within an explicit temporal window, for arbitrary relative phases. -/
namespace Rule30PairSeparation
open Rule30Packed

def pairAt (i t : Nat) : Pair :=
  (read (packed t) ((i:Int)-2),read (packed t) ((i:Int)-1))

theorem boundary_bit (t : Nat) : read (packed t) 0=true := by
  induction t with
  | zero => decide
  | succ t ih =>
    change read (next (packed t)) 0=true
    rw [read_next, ih]
    rfl

private theorem unxor (l c r : Bool) : xor (l ^^ (c || r)) (c || r)=l := by
  cases l <;> cases c <;> cases r <;> rfl

theorem pairAt_back (i t : Nat) : pairAt i t=back (pairAt (i+1) t) (pairAt (i+1) (t+1)) := by
  change (read (packed t) ((i:Int)-2),read (packed t) ((i:Int)-1)) =
    (xor (read (next (packed t)) (((i+1:Nat):Int)-1))
       (read (packed t) (((i+1:Nat):Int)-2) || read (packed t) (((i+1:Nat):Int)-1)),
     read (packed t) (((i+1:Nat):Int)-2))
  rw [show ((i+1:Nat):Int)-1=(i:Int) by omega,
    show ((i+1:Nat):Int)-2=(i:Int)-1 by omega,read_next,unxor]

theorem packed_separated (j i : Nat) (lt : i<j) (r s : Nat) :
    ∃k, k<j ∧ pairAt i (r+k) ≠ pairAt j (s+k) := by
  apply separated pairAt ?_ ?_ pairAt_back j i lt r s
  · intro t
    rfl
  · intro t
    change (false,read (packed t) 0)=(false,true)
    rw [boundary_bit]

/-- Here x is the literal single-seed orbit in arbitrary absolute coordinates.
Column pair i has offsets i−2,i−1 from the left-moving frontier. -/
def orbitPair (x : Nat → Int → Bool) (i t : Nat) : Pair :=
  (x t ((i:Int)-2-(t:Int)),x t ((i:Int)-1-(t:Int)))

theorem single_seed_separated (x : Nat → Int → Bool)
    (seed : ∀ z, x 0 z=decide (z=0))
    (step : ∀ t z, x (t+1) z=(x t (z-1) ^^ (x t z || x t (z+1))))
    (j i : Nat) (lt : i<j) (r s : Nat) :
    ∃k, k<j ∧ orbitPair x i (r+k) ≠ orbitPair x j (s+k) := by
  have bridge (a t : Nat) : pairAt a t=orbitPair x a t := by
    have e (z : Int) : read (packed t) z=x t (z-(t:Int)) := by
      have h := orbit_correct x seed step t (z-(t:Int))
      rwa [show z-(t:Int)+(t:Int)=z by omega] at h
    unfold pairAt orbitPair
    rw [e,e]
  obtain ⟨k,hk,hne⟩ := packed_separated j i lt r s
  exact ⟨k,hk,by rwa [← bridge,← bridge]⟩

end Rule30PairSeparation
#print axioms Rule30PairSeparation.boundary_bit
#print axioms Rule30PairSeparation.pairAt_back
#print axioms Rule30PairSeparation.packed_separated
#print axioms Rule30PairSeparation.single_seed_separated
