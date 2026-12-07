prelude
import AdjacentTransfer
import WitnessTorus
import EndpointSeeds

namespace Rule30JointOptimum
open Rule30SharpFlipTransfer (Orbit Law flips)
open Rule30PairTransfer (pairs)

def score (count : Orbit → Nat → Int → Nat → Nat) (u v w : Nat)
    (x : Orbit) (a n : Nat) (z : Int) : Nat :=
  u*count x a (z-1) n+v*count x a (z-3) n+w*count x a (z-6) n

def factor (u v w : Nat) := u*2+v*3+w*5

private theorem weighted_bound (u v w a b c d e f g : Nat)
    (ha : a≤2*d+e) (hb : b≤3*d+f) (hc : c≤5*d+g) :
    u*a+v*b+w*c≤factor u v w*d+(u*e+v*f+w*g) := by
  have h:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left u ha) (Nat.mul_le_mul_left v hb))
    (Nat.mul_le_mul_left w hc)
  calc
    _ ≤ _ := h
    _ = _ := by simp only [factor,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]; ac_rfl

private theorem mul_sample (u v w m : Nat) :
    u*(4*m)+v*(6*m)+w*(10*m)=factor u v w*(2*m) := by
  simp only [factor,Nat.add_mul,Nat.mul_assoc]
  rw [←Nat.mul_assoc 2 2 m,←Nat.mul_assoc 3 2 m,←Nat.mul_assoc 5 2 m]

private theorem leading (C A B : Nat) (h : ∀ m, C*(2*m)≤A*(2*m)+B) : C≤A := by
  apply Classical.byContradiction
  intro bad
  have d : A+1≤C := by omega
  have l:=Nat.mul_le_mul_right (2*(B+1)) d
  rw [Nat.add_mul,Nat.one_mul] at l
  have pick:=h (B+1)
  omega

theorem flip_upper (u v w : Nat) (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    score flips u v w x a n z≤factor u v w*flips x a z n+(u*2+v*4+w*8) :=
  weighted_bound _ _ _ _ _ _ _ _ _ _
    (Rule30AdjacentTransfer.adjacent_flip x law a n z)
    (Rule30SharpFlipTransfer.west3 x law a n z) (Rule30SharpFlipTransfer.west6 x law a n z)

theorem pair_upper (u v w : Nat) (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    score pairs u v w x a n z≤factor u v w*pairs x a z n+(u*1+v*3+w*6) :=
  weighted_bound _ _ _ _ _ _ _ _ _ _
    (Rule30AdjacentTransfer.adjacent_pair x law a n z)
    (Rule30PairTransfer.west3 x law a n z) (Rule30PairTransfer.west6 x law a n z)

theorem flip_optimal (u v w A B : Nat)
    (bd : ∀ x : Orbit, Law x → ∀ (a n : Nat) (z : Int),
      score flips u v w x a n z≤A*flips x a z n+B) :
    factor u v w≤A ∧ u*2+v*4+w*8≤B := by
  constructor
  · apply leading (B:=B)
    intro m
    obtain ⟨c,x,y,z⟩:=Rule30WitnessTorus.four_flip_counts m
    have sample:=bd _ Rule30WitnessTorus.wave_law 0 (10*m) 0
    change u*flips _ 0 (-1) _+v*flips _ 0 (-3) _+w*flips _ 0 (-6) _≤A*flips _ 0 0 _+B at sample
    rwa [x,y,z,c,mul_sample] at sample
  · obtain ⟨c,x,y,z⟩:=Rule30EndpointSeeds.flip_endpoint
    have sample:=bd Rule30EndpointSeeds.flipSeed (Rule30EndpointSeeds.orbit_law _ _) 0 8 0
    change u*flips _ 0 (-1) 8+v*flips _ 0 (-3) 8+w*flips _ 0 (-6) 8≤A*flips _ 0 0 8+B at sample
    simpa only [x,y,z,c,Nat.mul_zero,Nat.zero_add] using sample

private theorem torus_pairs (z : Int) (m : Nat) :
    flips Rule30WitnessTorus.wave 0 z (10*m)=2*pairs Rule30WitnessTorus.wave 0 z (10*m) := by
  have f:=Rule30PairTransfer.exact_flip_count _ Rule30WitnessTorus.wave_law 0 (10*m) z
  have settled : Rule30WitnessTorus.wave (10*m) z=Rule30WitnessTorus.wave 0 z := by
    unfold Rule30WitnessTorus.wave
    rw [show (10*m)%10=0%10 by omega]
  rw [Nat.zero_add,settled] at f
  omega

private theorem pair_sample (u v w m : Nat) :
    u*(2*m)+v*(3*m)+w*(5*m)=factor u v w*m := by
  simp only [factor,Nat.add_mul,Nat.mul_assoc]

theorem pair_optimal (u v w A B : Nat)
    (bd : ∀ x : Orbit, Law x → ∀ (a n : Nat) (z : Int),
      score pairs u v w x a n z≤A*pairs x a z n+B) :
    factor u v w≤A ∧ u*1+v*3+w*6≤B := by
  constructor
  · apply leading (B:=B)
    intro m
    let n:=2*m
    obtain ⟨c,x,y,z⟩:=Rule30WitnessTorus.four_flip_counts n
    have p0:=torus_pairs 0 n
    have p1:=torus_pairs (-1) n
    have p3:=torus_pairs (-3) n
    have p6:=torus_pairs (-6) n
    have a0 : pairs Rule30WitnessTorus.wave 0 0 (10*n)=n := by omega
    have a1 : pairs Rule30WitnessTorus.wave 0 (-1) (10*n)=2*n := by omega
    have a3 : pairs Rule30WitnessTorus.wave 0 (-3) (10*n)=3*n := by omega
    have a6 : pairs Rule30WitnessTorus.wave 0 (-6) (10*n)=5*n := by omega
    have sample:=bd _ Rule30WitnessTorus.wave_law 0 (10*n) 0
    change u*pairs _ 0 (-1) _+v*pairs _ 0 (-3) _+w*pairs _ 0 (-6) _≤A*pairs _ 0 0 _+B at sample
    rwa [a1,a3,a6,a0,pair_sample] at sample
  · obtain ⟨c,x,y,z⟩:=Rule30EndpointSeeds.pair_endpoint
    have sample:=bd Rule30EndpointSeeds.pairSeed (Rule30EndpointSeeds.orbit_law _ _) 0 13 0
    change u*pairs _ 0 (-1) 13+v*pairs _ 0 (-3) 13+w*pairs _ 0 (-6) 13≤A*pairs _ 0 0 13+B at sample
    simpa only [x,y,z,c,Nat.mul_zero,Nat.zero_add] using sample

end Rule30JointOptimum
#print axioms Rule30JointOptimum.flip_upper
#print axioms Rule30JointOptimum.flip_optimal
#print axioms Rule30JointOptimum.pair_upper
#print axioms Rule30JointOptimum.pair_optimal
