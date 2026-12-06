import W51EvenWallCheck
import W51SevenHistory

/-! Four distinct width-60 starts stay black at every even reading
through 112 and turn white at 114. The last one is the sponsor's
published witness. The heavy prefix belongs to one finite chunk. -/
namespace W51.EvenWall60Calibration

open W51.EvenWallCheck

def seed : Nat → Nat
  | 0 => 0xe77a4e77b62c62b
  | 1 => 0xe77a4e77b62c59d
  | 2 => 0xe77a4e77b8f99c3
  | _ => 0xe77a4e77b8f99b5

def oddRead (n i : Nat) := (scalar n (2*i+1)).testBit 0

def last113 (c : Nat) := lastMask 113 0 (initialRow 60 113 18 c) (W51.BitParallel.mask 18)

def target (c : Nat) := if c=1400 then 15 <<< 1992 else 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem witnesses : ∀ i : Fin 4, seed i.val<2^60 ∧
    (∀ t : Fin 57, (scalar (seed i.val) (2*t.val)).testBit 0=true) ∧
    (scalar (seed i.val) 114).testBit 0=false ∧
    W51.SevenHistory.pack (oddRead (seed i.val)) 30 0=1400*2^18+1992+i.val := by decide +kernel

theorem heavy : last113 1400=target 1400 := by decide +kernel
theorem first : last113 0=target 0 := by decide +kernel

#print axioms witnesses
#print axioms heavy
#print axioms first
end W51.EvenWall60Calibration
