prelude
import WesternCountingCore

namespace Rule30AdjacentTransfer
open Rule30SharpFlipTransfer (Orbit Law bit tick flips)
open Rule30PairTransfer (pairs)

private def flipPotential (b c d : Bool) : Nat :=
  (if b then (if c then (if d then 1 else 1) else (if d then 1 else 1)) else (if c then (if d then 0 else 0) else (if d then 2 else 0)))

private theorem flipStep : ∀ a b c d e : Bool,
    bit (b ^^ (tick a b c)) + flipPotential b c d ≤
      2*bit (c ^^ (tick b c d)) + flipPotential (tick a b c) (tick b c d) (tick c d e) := by decide

theorem adjacent_flip (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    flips x a (z-1) n ≤ 2*flips x a z n+2 := by
  let pot (t : Nat) := flipPotential (x t (z-1)) (x t z) (x t (z+1))
  have bound : ∀ b c d : Bool, flipPotential b c d≤2 := by decide
  have step (t : Nat) : bit (x t (z-1) ^^ x (t+1) (z-1)) + pot t ≤ 2*bit (x t z ^^ x (t+1) z) + pot (t+1) := by
    have forward (i : Int) : x (t+1) i=tick (x t (i-1)) (x t i) (x t (i+1)) := law t i
    unfold pot
    simp only [forward,show z-1-1=z-2 by omega,show z-1+1=z by omega,
      show z+1-1=z by omega,show z+1+1=z+2 by omega]
    exact flipStep _ _ _ _ _
  have tally (i : Nat) : flips x a (z-1) i + pot a ≤ 2*flips x a z i + pot (a+i) := by
    induction i with
    | zero => simp [flips]
    | succ i ih =>
      have st:=step (a+i)
      simp only [flips,Nat.mul_add,show a+(i+1)=a+i+1 by omega]
      omega
  have t:=tally n
  have b : pot (a+n)≤2 := bound _ _ _
  omega

private def pairPotential (b c d : Bool) : Nat :=
  (if b then (if c then (if d then 1 else 1) else (if d then 0 else 0)) else (if c then (if d then 1 else 1) else (if d then 1 else 0)))

private theorem pairStep : ∀ a b c d e : Bool,
    bit (a && b) + pairPotential b c d ≤
      2*bit (b && c) + pairPotential (tick a b c) (tick b c d) (tick c d e) := by decide

theorem adjacent_pair (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    pairs x a (z-1) n ≤ 2*pairs x a z n+1 := by
  let pot (t : Nat) := pairPotential (x t (z-1)) (x t z) (x t (z+1))
  have bound : ∀ b c d : Bool, pairPotential b c d≤1 := by decide
  have step (t : Nat) : bit (x t (z-2) && x t (z-1)) + pot t ≤ 2*bit (x t (z-1) && x t z) + pot (t+1) := by
    have forward (i : Int) : x (t+1) i=tick (x t (i-1)) (x t i) (x t (i+1)) := law t i
    unfold pot
    simp only [forward,show z-1-1=z-2 by omega,show z-1+1=z by omega,
      show z+1-1=z by omega,show z+1+1=z+2 by omega]
    exact pairStep _ _ _ _ _
  have tally (i : Nat) : pairs x a (z-1) i + pot a ≤ 2*pairs x a z i + pot (a+i) := by
    induction i with
    | zero => simp [pairs]
    | succ i ih =>
      have st:=step (a+i)
      simp only [pairs,Nat.mul_add,show a+(i+1)=a+i+1 by omega,show z-1-1=z-2 by omega]
      omega
  have t:=tally n
  have b : pot (a+n)≤1 := bound _ _ _
  omega

/-- Combined with odd transfer this controls the activity at every nonzero western distance. -/
theorem even_transfer (x : Orbit) (law : Law x) (a n j : Nat) (z : Int) :
    flips x a (z-((2*j+2:Nat):Int)) n ≤ (4*j+4)*flips x a z (n+2*j+1)+4 := by
  have one:=adjacent_flip x law a n (z-((2*j+1:Nat):Int))
  rw [show z-((2*j+1:Nat):Int)-1=z-((2*j+2:Nat):Int) by omega] at one
  have two:=Rule30WesternCountingCore.odd_transfer x law a n j z
  have twice:=Nat.mul_le_mul_left 2 two
  rw [Nat.mul_add,←Nat.mul_assoc,show 2*(2*j+2)=4*j+4 by omega] at twice
  omega

end Rule30AdjacentTransfer
#print axioms Rule30AdjacentTransfer.adjacent_flip
#print axioms Rule30AdjacentTransfer.adjacent_pair
#print axioms Rule30AdjacentTransfer.even_transfer
