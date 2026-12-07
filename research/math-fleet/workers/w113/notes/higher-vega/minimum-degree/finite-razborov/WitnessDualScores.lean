prelude
import FiveHardGuard

/-! The incidence scores of every terminal in the four physical witness-neighbor
trees. Each field of Input is adjacency to one of the eleven marked vertices. -/
namespace W113.WitnessDualScores
open W113.FiveHardGuard
set_option maxHeartbeats 0
set_option maxRecDepth 30000

structure Input where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool

def permitted (p : Input) : Bool :=
  legal p.b0 p.b1 p.b2 p.b3 p.b4 p.b5 p.b6 p.b7 p.b8 p.b9 p.b10

def avoid40 (p : Input) : Bool := !p.b3 && !p.b5
def exact40 (p : Input) : Bool := !p.b0 && !p.b1 && !p.b2 && p.b3 && !p.b4 && p.b5 && !p.b6 && !p.b7 && !p.b8 && !p.b9 && !p.b10
def avoid41 (p : Input) : Bool := !p.b0 && !p.b3 && !p.b5
def exact41 (p : Input) : Bool := p.b0 && !p.b1 && !p.b2 && p.b3 && !p.b4 && p.b5 && !p.b6 && !p.b7 && !p.b8 && !p.b9 && !p.b10
def avoid74 (p : Input) : Bool := !p.b1 && !p.b3 && !p.b6
def exact74 (p : Input) : Bool := !p.b0 && p.b1 && !p.b2 && p.b3 && !p.b4 && !p.b5 && p.b6 && !p.b7 && !p.b8 && !p.b9 && !p.b10
def avoid104 (p : Input) : Bool := !p.b3 && !p.b5 && !p.b6
def exact104 (p : Input) : Bool := !p.b0 && !p.b1 && !p.b2 && p.b3 && !p.b4 && p.b5 && p.b6 && !p.b7 && !p.b8 && !p.b9 && !p.b10
def avoid129 (p : Input) : Bool := !p.b0 && !p.b7
def exact129 (p : Input) : Bool := p.b0 && !p.b1 && !p.b2 && !p.b3 && !p.b4 && !p.b5 && !p.b6 && p.b7 && !p.b8 && !p.b9 && !p.b10
def avoid133 (p : Input) : Bool := !p.b0 && !p.b2 && !p.b7
def exact133 (p : Input) : Bool := p.b0 && !p.b1 && p.b2 && !p.b3 && !p.b4 && !p.b5 && !p.b6 && p.b7 && !p.b8 && !p.b9 && !p.b10
def avoid257 (p : Input) : Bool := !p.b0 && !p.b8
def exact257 (p : Input) : Bool := p.b0 && !p.b1 && !p.b2 && !p.b3 && !p.b4 && !p.b5 && !p.b6 && !p.b7 && p.b8 && !p.b9 && !p.b10
def avoid265 (p : Input) : Bool := !p.b0 && !p.b3 && !p.b8
def exact265 (p : Input) : Bool := p.b0 && !p.b1 && !p.b2 && p.b3 && !p.b4 && !p.b5 && !p.b6 && !p.b7 && p.b8 && !p.b9 && !p.b10
def avoid385 (p : Input) : Bool := !p.b0 && !p.b7 && !p.b8
def exact385 (p : Input) : Bool := p.b0 && !p.b1 && !p.b2 && !p.b3 && !p.b4 && !p.b5 && !p.b6 && p.b7 && p.b8 && !p.b9 && !p.b10
def avoid514 (p : Input) : Bool := !p.b1 && !p.b9
def exact514 (p : Input) : Bool := !p.b0 && p.b1 && !p.b2 && !p.b3 && !p.b4 && !p.b5 && !p.b6 && !p.b7 && !p.b8 && p.b9 && !p.b10
def avoid516 (p : Input) : Bool := !p.b2 && !p.b9
def exact516 (p : Input) : Bool := !p.b0 && !p.b1 && p.b2 && !p.b3 && !p.b4 && !p.b5 && !p.b6 && !p.b7 && !p.b8 && p.b9 && !p.b10
def avoid530 (p : Input) : Bool := !p.b1 && !p.b4 && !p.b9
def exact530 (p : Input) : Bool := !p.b0 && p.b1 && !p.b2 && !p.b3 && p.b4 && !p.b5 && !p.b6 && !p.b7 && !p.b8 && p.b9 && !p.b10
def avoid532 (p : Input) : Bool := !p.b2 && !p.b4 && !p.b9
def exact532 (p : Input) : Bool := !p.b0 && !p.b1 && p.b2 && !p.b3 && p.b4 && !p.b5 && !p.b6 && !p.b7 && !p.b8 && p.b9 && !p.b10
def avoid548 (p : Input) : Bool := !p.b2 && !p.b5 && !p.b9
def exact548 (p : Input) : Bool := !p.b0 && !p.b1 && p.b2 && !p.b3 && !p.b4 && p.b5 && !p.b6 && !p.b7 && !p.b8 && p.b9 && !p.b10
def avoid770 (p : Input) : Bool := !p.b1 && !p.b8 && !p.b9
def exact770 (p : Input) : Bool := !p.b0 && p.b1 && !p.b2 && !p.b3 && !p.b4 && !p.b5 && !p.b6 && !p.b7 && p.b8 && p.b9 && !p.b10

inductive Leaf where
  | c0p000000
  | c0p000001
  | c0p00001
  | c0p0001
  | c0p001
  | c0p010
  | c0p011
  | c0p10
  | c0p11
  | c1p000000
  | c1p000001
  | c1p00001
  | c1p0001
  | c1p001
  | c1p010
  | c1p011
  | c1p10
  | c1p11
  | c2p000000000
  | c2p000000001
  | c2p00000001
  | c2p0000001
  | c2p000001
  | c2p00001
  | c2p0001
  | c2p001
  | c2p01
  | c2p1
  | c3p000000000
  | c3p000000001
  | c3p00000001
  | c3p0000001
  | c3p000001
  | c3p00001
  | c3p0001
  | c3p001
  | c3p01
  | c3p1

def score (leaf : Leaf) (p : Input) : Nat :=
  match leaf with
  | .c0p000000 => 2 * count p.b0 + 2 * count p.b2 + 2 * count p.b8 + 2 * count p.b9 + 2 * count ((avoid385 p) && !(exact532 p) && !(exact548 p) && !(exact516 p)) + 2 * count ((avoid548 p) && !(exact265 p) && !(exact385 p) && !(exact257 p))
  | .c0p000001 => 18 * count p.b0 + 10 * count p.b1 + 20 * count p.b2 + 6 * count p.b3 + 6 * count p.b4 + 6 * count p.b5 + 4 * count p.b6 + 6 * count p.b7 + 16 * count p.b8 + 18 * count p.b9 + 12 * count p.b10 + 8 * count ((avoid385 p) && !(exact532 p) && !(exact548 p)) + 10 * count ((avoid548 p) && !(exact265 p) && !(exact385 p) && !(exact257 p)) + 4 * count ((avoid385 p) && !(exact532 p) && !(exact548 p) || avoid516 p)
  | .c0p00001 => 20 * count p.b0 + 10 * count p.b1 + 18 * count p.b2 + 6 * count p.b3 + 6 * count p.b4 + 6 * count p.b5 + 4 * count p.b6 + 6 * count p.b7 + 18 * count p.b8 + 16 * count p.b9 + 12 * count p.b10 + 10 * count ((avoid385 p) && !(exact532 p) && !(exact548 p)) + 8 * count ((avoid548 p) && !(exact265 p) && !(exact385 p)) + 4 * count ((avoid548 p) && !(exact265 p) && !(exact385 p) || avoid257 p)
  | .c0p0001 => 4 * count p.b0 + 4 * count p.b1 + 4 * count p.b2 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 4 * count p.b8 + 4 * count p.b9 + 4 * count p.b10 + 2 * count ((avoid548 p) && !(exact265 p) || avoid385 p)
  | .c0p001 => 4 * count p.b0 + 4 * count p.b1 + 4 * count p.b2 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 4 * count p.b8 + 4 * count p.b9 + 4 * count p.b10 + 2 * count ((avoid385 p) && !(exact532 p) || avoid548 p)
  | .c0p010 => 12 * count p.b0 + 10 * count p.b1 + 14 * count p.b2 + 6 * count p.b3 + 6 * count p.b4 + 6 * count p.b5 + 4 * count p.b6 + 6 * count p.b7 + 10 * count p.b8 + 12 * count p.b9 + 12 * count p.b10 + 2 * count ((avoid385 p) && !(exact548 p)) + 4 * count ((avoid548 p) && !(exact265 p)) + 4 * count ((avoid385 p) && !(exact548 p) || avoid532 p)
  | .c0p011 => 4 * count p.b0 + 4 * count p.b1 + 4 * count p.b2 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 4 * count p.b8 + 4 * count p.b9 + 4 * count p.b10 + 2 * count ((avoid385 p) || avoid548 p)
  | .c0p10 => 14 * count p.b0 + 10 * count p.b1 + 12 * count p.b2 + 6 * count p.b3 + 6 * count p.b4 + 6 * count p.b5 + 4 * count p.b6 + 6 * count p.b7 + 12 * count p.b8 + 10 * count p.b9 + 12 * count p.b10 + 4 * count ((avoid385 p)) + 2 * count ((avoid548 p) && !(exact385 p)) + 4 * count ((avoid548 p) && !(exact385 p) || avoid265 p)
  | .c0p11 => 4 * count p.b0 + 4 * count p.b1 + 4 * count p.b2 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 4 * count p.b8 + 4 * count p.b9 + 4 * count p.b10 + 2 * count ((avoid548 p) || avoid385 p)
  | .c1p000000 => 2 * count p.b0 + 2 * count p.b2 + 2 * count p.b8 + 2 * count p.b9 + 2 * count ((avoid385 p) && !(exact532 p) && !(exact548 p) && !(exact516 p)) + 2 * count ((avoid548 p) && !(exact265 p) && !(exact385 p) && !(exact257 p))
  | .c1p000001 => 20 * count p.b0 + 12 * count p.b1 + 18 * count p.b2 + 6 * count p.b3 + 6 * count p.b4 + 6 * count p.b5 + 2 * count p.b6 + 6 * count p.b7 + 20 * count p.b8 + 18 * count p.b9 + 12 * count p.b10 + 10 * count ((avoid385 p) && !(exact532 p) && !(exact548 p) && !(exact516 p)) + 2 * count ((avoid770 p)) + 8 * count ((avoid548 p) && !(exact265 p) && !(exact385 p)) + 4 * count ((avoid548 p) && !(exact265 p) && !(exact385 p) || avoid257 p)
  | .c1p00001 => 18 * count p.b0 + 12 * count p.b1 + 20 * count p.b2 + 6 * count p.b3 + 6 * count p.b4 + 6 * count p.b5 + 2 * count p.b6 + 6 * count p.b7 + 18 * count p.b8 + 20 * count p.b9 + 12 * count p.b10 + 8 * count ((avoid385 p) && !(exact532 p) && !(exact548 p)) + 2 * count ((avoid770 p)) + 10 * count ((avoid548 p) && !(exact265 p) && !(exact385 p)) + 4 * count ((avoid385 p) && !(exact532 p) && !(exact548 p) || avoid516 p)
  | .c1p0001 => 4 * count p.b0 + 4 * count p.b1 + 4 * count p.b2 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 4 * count p.b8 + 4 * count p.b9 + 4 * count p.b10 + 2 * count ((avoid385 p) && !(exact532 p) || avoid548 p)
  | .c1p001 => 4 * count p.b0 + 4 * count p.b1 + 4 * count p.b2 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 4 * count p.b8 + 4 * count p.b9 + 4 * count p.b10 + 2 * count ((avoid548 p) && !(exact265 p) || avoid385 p)
  | .c1p010 => 14 * count p.b0 + 12 * count p.b1 + 12 * count p.b2 + 6 * count p.b3 + 6 * count p.b4 + 6 * count p.b5 + 2 * count p.b6 + 6 * count p.b7 + 14 * count p.b8 + 12 * count p.b9 + 12 * count p.b10 + 4 * count ((avoid385 p) && !(exact532 p)) + 2 * count ((avoid770 p)) + 2 * count ((avoid548 p) && !(exact385 p)) + 4 * count ((avoid548 p) && !(exact385 p) || avoid265 p)
  | .c1p011 => 4 * count p.b0 + 4 * count p.b1 + 4 * count p.b2 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 4 * count p.b8 + 4 * count p.b9 + 4 * count p.b10 + 2 * count ((avoid548 p) || avoid385 p)
  | .c1p10 => 12 * count p.b0 + 12 * count p.b1 + 14 * count p.b2 + 6 * count p.b3 + 6 * count p.b4 + 6 * count p.b5 + 2 * count p.b6 + 6 * count p.b7 + 12 * count p.b8 + 14 * count p.b9 + 12 * count p.b10 + 2 * count ((avoid385 p) && !(exact548 p)) + 2 * count ((avoid770 p)) + 4 * count ((avoid548 p)) + 4 * count ((avoid385 p) && !(exact548 p) || avoid532 p)
  | .c1p11 => 4 * count p.b0 + 4 * count p.b1 + 4 * count p.b2 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 4 * count p.b8 + 4 * count p.b9 + 4 * count p.b10 + 2 * count ((avoid385 p) || avoid548 p)
  | .c2p000000000 => 2 * count p.b1 + 2 * count p.b3 + 2 * count p.b5 + 2 * count p.b9 + 2 * count ((avoid770 p) && !(exact104 p) && !(exact41 p) && !(exact40 p)) + 2 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact514 p) && !(exact129 p) && !(exact770 p))
  | .c2p000000001 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b2 + 4 * count p.b3 + 2 * count p.b5 + 2 * count p.b6 + 2 * count p.b7 + 2 * count p.b8 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid385 p) && !(exact74 p)) + 2 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact514 p) && !(exact129 p) && !(exact770 p)) + 2 * count ((avoid770 p) && !(exact104 p) && !(exact41 p) || avoid40 p)
  | .c2p00000001 => 10 * count p.b0 + 8 * count p.b1 + 8 * count p.b2 + 8 * count p.b3 + 4 * count p.b4 + 2 * count p.b5 + 4 * count p.b6 + 6 * count p.b7 + 10 * count p.b8 + 8 * count p.b9 + 8 * count p.b10 + 6 * count ((avoid385 p) && !(exact74 p)) + 4 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact514 p) && !(exact129 p) || avoid770 p)
  | .c2p0000001 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 2 * count p.b8 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid770 p) && !(exact104 p) && !(exact41 p)) + 2 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact514 p) || avoid129 p)
  | .c2p000001 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b2 + 2 * count p.b3 + 2 * count p.b6 + 2 * count p.b7 + 2 * count p.b8 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid385 p) && !(exact74 p)) + 2 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) || avoid514 p)
  | .c2p00001 => 2 * count p.b0 + 2 * count p.b1 + 4 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b6 + 2 * count p.b7 + 2 * count p.b8 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid770 p) && !(exact104 p) && !(exact41 p)) + 2 * count ((avoid104 p) && !(exact530 p) && !(exact133 p)) + 2 * count ((avoid385 p) || avoid74 p)
  | .c2p0001 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b2 + 4 * count p.b3 + 2 * count p.b5 + 2 * count p.b6 + 2 * count p.b7 + 2 * count p.b8 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid385 p)) + 2 * count ((avoid104 p) && !(exact530 p) && !(exact133 p)) + 2 * count ((avoid770 p) && !(exact104 p) || avoid41 p)
  | .c2p001 => 10 * count p.b0 + 8 * count p.b1 + 8 * count p.b2 + 8 * count p.b3 + 4 * count p.b4 + 2 * count p.b5 + 4 * count p.b6 + 6 * count p.b7 + 10 * count p.b8 + 8 * count p.b9 + 8 * count p.b10 + 6 * count ((avoid385 p)) + 4 * count ((avoid770 p) || avoid104 p)
  | .c2p01 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 2 * count p.b8 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid770 p)) + 2 * count ((avoid104 p) && !(exact530 p) || avoid133 p)
  | .c2p1 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b2 + 2 * count p.b3 + 2 * count p.b6 + 2 * count p.b7 + 2 * count p.b8 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid385 p)) + 2 * count ((avoid104 p) || avoid530 p)
  | .c3p000000000 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b2 + 2 * count p.b3 + 2 * count p.b5 + 2 * count p.b8 + 4 * count p.b9 + 2 * count ((avoid385 p) && !(exact532 p) && !(exact74 p) && !(exact516 p) && !(exact548 p)) + 2 * count ((avoid770 p)) + 2 * count ((avoid548 p)) + 2 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact385 p) && !(exact514 p) && !(exact770 p))
  | .c3p000000001 => 18 * count p.b0 + 10 * count p.b1 + 14 * count p.b2 + 16 * count p.b3 + 4 * count p.b4 + 4 * count p.b5 + 8 * count p.b6 + 10 * count p.b7 + 18 * count p.b8 + 16 * count p.b9 + 8 * count p.b10 + 18 * count ((avoid385 p) && !(exact532 p) && !(exact74 p) && !(exact516 p) && !(exact548 p)) + 4 * count ((avoid548 p)) + 2 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact385 p) && !(exact514 p)) + 10 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact385 p) && !(exact514 p) || avoid770 p)
  | .c3p00000001 => 16 * count p.b0 + 10 * count p.b1 + 10 * count p.b2 + 10 * count p.b3 + 4 * count p.b4 + 10 * count p.b5 + 6 * count p.b6 + 8 * count p.b7 + 8 * count p.b8 + 12 * count p.b9 + 8 * count p.b10 + 2 * count ((avoid385 p) && !(exact532 p) && !(exact74 p) && !(exact516 p)) + 10 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact385 p) && !(exact514 p)) + 10 * count ((avoid385 p) && !(exact532 p) && !(exact74 p) && !(exact516 p) || avoid548 p)
  | .c3p0000001 => 4 * count p.b0 + 4 * count p.b1 + 6 * count p.b2 + 4 * count p.b3 + 2 * count p.b5 + 4 * count p.b6 + 2 * count p.b7 + 4 * count p.b8 + 6 * count p.b9 + 4 * count p.b10 + 4 * count ((avoid385 p) && !(exact532 p) && !(exact74 p) && !(exact516 p)) + 2 * count ((avoid548 p)) + 4 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact385 p) || avoid514 p)
  | .c3p000001 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b2 + 2 * count p.b3 + 2 * count p.b5 + 2 * count p.b6 + 2 * count p.b7 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact385 p)) + 2 * count ((avoid385 p) && !(exact532 p) && !(exact74 p) || avoid516 p)
  | .c3p00001 => 6 * count p.b0 + 4 * count p.b1 + 4 * count p.b2 + 6 * count p.b3 + 2 * count p.b4 + 4 * count p.b5 + 2 * count p.b6 + 2 * count p.b7 + 6 * count p.b8 + 8 * count p.b9 + 2 * count p.b10 + 4 * count ((avoid385 p) && !(exact532 p)) + 4 * count ((avoid770 p)) + 4 * count ((avoid548 p)) + 4 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) && !(exact385 p)) + 2 * count ((avoid385 p) && !(exact532 p) || avoid74 p)
  | .c3p0001 => 6 * count p.b0 + 6 * count p.b1 + 6 * count p.b2 + 6 * count p.b3 + 6 * count p.b4 + 8 * count p.b5 + 2 * count p.b6 + 2 * count p.b7 + 8 * count p.b8 + 8 * count p.b9 + 4 * count p.b10 + 6 * count ((avoid770 p)) + 6 * count ((avoid548 p)) + 6 * count ((avoid104 p) && !(exact530 p) && !(exact133 p) || avoid385 p)
  | .c3p001 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b3 + 2 * count p.b4 + 2 * count p.b5 + 2 * count p.b7 + 2 * count p.b8 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid770 p)) + 2 * count ((avoid104 p) && !(exact530 p) || avoid133 p)
  | .c3p01 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b2 + 2 * count p.b3 + 2 * count p.b6 + 2 * count p.b7 + 2 * count p.b8 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid385 p) && !(exact532 p)) + 2 * count ((avoid104 p) || avoid530 p)
  | .c3p1 => 2 * count p.b0 + 2 * count p.b1 + 2 * count p.b2 + 2 * count p.b3 + 2 * count p.b5 + 2 * count p.b6 + 2 * count p.b7 + 2 * count p.b9 + 2 * count p.b10 + 2 * count ((avoid104 p)) + 2 * count ((avoid385 p) || avoid532 p)

def ceiling : Leaf → Nat
  | .c0p000000 => 4
  | .c0p000001 => 50
  | .c0p00001 => 50
  | .c0p0001 => 12
  | .c0p001 => 12
  | .c0p010 => 38
  | .c0p011 => 12
  | .c0p10 => 38
  | .c0p11 => 12
  | .c1p000000 => 4
  | .c1p000001 => 52
  | .c1p00001 => 52
  | .c1p0001 => 12
  | .c1p001 => 12
  | .c1p010 => 40
  | .c1p011 => 12
  | .c1p10 => 40
  | .c1p11 => 12
  | .c2p000000000 => 4
  | .c2p000000001 => 10
  | .c2p00000001 => 30
  | .c2p0000001 => 8
  | .c2p000001 => 8
  | .c2p00001 => 10
  | .c2p0001 => 10
  | .c2p001 => 30
  | .c2p01 => 8
  | .c2p1 => 8
  | .c3p000000000 => 8
  | .c3p000000001 => 56
  | .c3p00000001 => 44
  | .c3p0000001 => 18
  | .c3p000001 => 8
  | .c3p00001 => 22
  | .c3p0001 => 28
  | .c3p001 => 8
  | .c3p01 => 8
  | .c3p1 => 8

def degreeMultiplier : Leaf → Nat
  | .c0p000000 => 12
  | .c0p000001 => 148
  | .c0p00001 => 148
  | .c0p0001 => 36
  | .c0p001 => 36
  | .c0p010 => 112
  | .c0p011 => 36
  | .c0p10 => 112
  | .c0p11 => 36
  | .c1p000000 => 12
  | .c1p000001 => 154
  | .c1p00001 => 154
  | .c1p0001 => 36
  | .c1p001 => 36
  | .c1p010 => 118
  | .c1p011 => 36
  | .c1p10 => 118
  | .c1p11 => 36
  | .c2p000000000 => 12
  | .c2p000000001 => 30
  | .c2p00000001 => 90
  | .c2p0000001 => 24
  | .c2p000001 => 24
  | .c2p00001 => 30
  | .c2p0001 => 30
  | .c2p001 => 90
  | .c2p01 => 24
  | .c2p1 => 24
  | .c3p000000000 => 24
  | .c3p000000001 => 170
  | .c3p00000001 => 134
  | .c3p0000001 => 54
  | .c3p000001 => 24
  | .c3p00001 => 66
  | .c3p0001 => 86
  | .c3p001 => 24
  | .c3p01 => 24
  | .c3p1 => 24

def valid (leaf : Leaf) (p : Input) : Bool := decide (score leaf p ≤ ceiling leaf)

def checkRow (p : Input) : Bool :=
  given (permitted p)
    (both (valid .c0p000000 p) (both (valid .c0p000001 p) (both (valid .c0p00001 p) (both (valid .c0p0001 p) (both (valid .c0p001 p) (both (valid .c0p010 p) (both (valid .c0p011 p) (both (valid .c0p10 p) (both (valid .c0p11 p) (both (valid .c1p000000 p) (both (valid .c1p000001 p) (both (valid .c1p00001 p) (both (valid .c1p0001 p) (both (valid .c1p001 p) (both (valid .c1p010 p) (both (valid .c1p011 p) (both (valid .c1p10 p) (both (valid .c1p11 p) (both (valid .c2p000000000 p) (both (valid .c2p000000001 p) (both (valid .c2p00000001 p) (both (valid .c2p0000001 p) (both (valid .c2p000001 p) (both (valid .c2p00001 p) (both (valid .c2p0001 p) (both (valid .c2p001 p) (both (valid .c2p01 p) (both (valid .c2p1 p) (both (valid .c3p000000000 p) (both (valid .c3p000000001 p) (both (valid .c3p00000001 p) (both (valid .c3p0000001 p) (both (valid .c3p000001 p) (both (valid .c3p00001 p) (both (valid .c3p0001 p) (both (valid .c3p001 p) (both (valid .c3p01 p) (both (valid .c3p1 p) (true)))))))))))))))))))))))))))))))))))))))

def sweep (b0 b1 b2 : Bool) : Bool :=
  all fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
theorem sweep0 : sweep false false false = true := rfl
theorem sweep1 : sweep true false false = true := rfl
theorem sweep2 : sweep false true false = true := rfl
theorem sweep3 : sweep true true false = true := rfl
theorem sweep4 : sweep false false true = true := rfl
theorem sweep5 : sweep true false true = true := rfl
theorem sweep6 : sweep false true true = true := rfl
theorem sweep7 : sweep true true true = true := rfl

theorem sweep_all (b0 b1 b2 : Bool) : sweep b0 b1 b2 = true := by
  cases b0 <;> cases b1 <;> cases b2
  · exact sweep0
  · exact sweep4
  · exact sweep2
  · exact sweep6
  · exact sweep1
  · exact sweep5
  · exact sweep3
  · exact sweep7

theorem profile_row (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ = true := by
  have h3 := pick (fun b3 => all fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩) (sweep_all b0 b1 b2) b3
  have h4 := pick (fun b4 => all fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩) h3 b4
  have h5 := pick (fun b5 => all fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩) h4 b5
  have h6 := pick (fun b6 => all fun b7 => all fun b8 => all fun b9 => all fun b10 => checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩) h5 b6
  have h7 := pick (fun b7 => all fun b8 => all fun b9 => all fun b10 => checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩) h6 b7
  have h8 := pick (fun b8 => all fun b9 => all fun b10 => checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩) h7 b8
  have h9 := pick (fun b9 => all fun b10 => checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩) h8 b9
  have h10 := pick (fun b10 => checkRow ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩) h9 b10
  exact h10

theorem leaf_bound (p : Input) (hp : permitted p = true) (leaf : Leaf) : score leaf p ≤ ceiling leaf := by
  cases p with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 =>
    have ok0 := strip _ _ (profile_row b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) hp
    have ok1 := right _ _ ok0
    have ok2 := right _ _ ok1
    have ok3 := right _ _ ok2
    have ok4 := right _ _ ok3
    have ok5 := right _ _ ok4
    have ok6 := right _ _ ok5
    have ok7 := right _ _ ok6
    have ok8 := right _ _ ok7
    have ok9 := right _ _ ok8
    have ok10 := right _ _ ok9
    have ok11 := right _ _ ok10
    have ok12 := right _ _ ok11
    have ok13 := right _ _ ok12
    have ok14 := right _ _ ok13
    have ok15 := right _ _ ok14
    have ok16 := right _ _ ok15
    have ok17 := right _ _ ok16
    have ok18 := right _ _ ok17
    have ok19 := right _ _ ok18
    have ok20 := right _ _ ok19
    have ok21 := right _ _ ok20
    have ok22 := right _ _ ok21
    have ok23 := right _ _ ok22
    have ok24 := right _ _ ok23
    have ok25 := right _ _ ok24
    have ok26 := right _ _ ok25
    have ok27 := right _ _ ok26
    have ok28 := right _ _ ok27
    have ok29 := right _ _ ok28
    have ok30 := right _ _ ok29
    have ok31 := right _ _ ok30
    have ok32 := right _ _ ok31
    have ok33 := right _ _ ok32
    have ok34 := right _ _ ok33
    have ok35 := right _ _ ok34
    have ok36 := right _ _ ok35
    have ok37 := right _ _ ok36
    cases leaf with
    | c0p000000 => exact of_decide_eq_true (left _ _ ok0)
    | c0p000001 => exact of_decide_eq_true (left _ _ ok1)
    | c0p00001 => exact of_decide_eq_true (left _ _ ok2)
    | c0p0001 => exact of_decide_eq_true (left _ _ ok3)
    | c0p001 => exact of_decide_eq_true (left _ _ ok4)
    | c0p010 => exact of_decide_eq_true (left _ _ ok5)
    | c0p011 => exact of_decide_eq_true (left _ _ ok6)
    | c0p10 => exact of_decide_eq_true (left _ _ ok7)
    | c0p11 => exact of_decide_eq_true (left _ _ ok8)
    | c1p000000 => exact of_decide_eq_true (left _ _ ok9)
    | c1p000001 => exact of_decide_eq_true (left _ _ ok10)
    | c1p00001 => exact of_decide_eq_true (left _ _ ok11)
    | c1p0001 => exact of_decide_eq_true (left _ _ ok12)
    | c1p001 => exact of_decide_eq_true (left _ _ ok13)
    | c1p010 => exact of_decide_eq_true (left _ _ ok14)
    | c1p011 => exact of_decide_eq_true (left _ _ ok15)
    | c1p10 => exact of_decide_eq_true (left _ _ ok16)
    | c1p11 => exact of_decide_eq_true (left _ _ ok17)
    | c2p000000000 => exact of_decide_eq_true (left _ _ ok18)
    | c2p000000001 => exact of_decide_eq_true (left _ _ ok19)
    | c2p00000001 => exact of_decide_eq_true (left _ _ ok20)
    | c2p0000001 => exact of_decide_eq_true (left _ _ ok21)
    | c2p000001 => exact of_decide_eq_true (left _ _ ok22)
    | c2p00001 => exact of_decide_eq_true (left _ _ ok23)
    | c2p0001 => exact of_decide_eq_true (left _ _ ok24)
    | c2p001 => exact of_decide_eq_true (left _ _ ok25)
    | c2p01 => exact of_decide_eq_true (left _ _ ok26)
    | c2p1 => exact of_decide_eq_true (left _ _ ok27)
    | c3p000000000 => exact of_decide_eq_true (left _ _ ok28)
    | c3p000000001 => exact of_decide_eq_true (left _ _ ok29)
    | c3p00000001 => exact of_decide_eq_true (left _ _ ok30)
    | c3p0000001 => exact of_decide_eq_true (left _ _ ok31)
    | c3p000001 => exact of_decide_eq_true (left _ _ ok32)
    | c3p00001 => exact of_decide_eq_true (left _ _ ok33)
    | c3p0001 => exact of_decide_eq_true (left _ _ ok34)
    | c3p001 => exact of_decide_eq_true (left _ _ ok35)
    | c3p01 => exact of_decide_eq_true (left _ _ ok36)
    | c3p1 => exact of_decide_eq_true (left _ _ ok37)

def thresholdNum : Leaf → Nat
  | .c0p000000 => 19
  | .c0p000001 => 19
  | .c0p00001 => 19
  | .c0p0001 => 19
  | .c0p001 => 19
  | .c0p010 => 19
  | .c0p011 => 19
  | .c0p10 => 19
  | .c0p11 => 19
  | .c1p000000 => 20
  | .c1p000001 => 20
  | .c1p00001 => 20
  | .c1p0001 => 20
  | .c1p001 => 20
  | .c1p010 => 20
  | .c1p011 => 20
  | .c1p10 => 20
  | .c1p11 => 20
  | .c2p000000000 => 1
  | .c2p000000001 => 1
  | .c2p00000001 => 1
  | .c2p0000001 => 1
  | .c2p000001 => 1
  | .c2p00001 => 1
  | .c2p0001 => 1
  | .c2p001 => 1
  | .c2p01 => 1
  | .c2p1 => 1
  | .c3p000000000 => 1
  | .c3p000000001 => 1
  | .c3p00000001 => 1
  | .c3p0000001 => 1
  | .c3p000001 => 1
  | .c3p00001 => 1
  | .c3p0001 => 1
  | .c3p001 => 1
  | .c3p01 => 1
  | .c3p1 => 1

def thresholdDen : Leaf → Nat
  | .c0p000000 => 56
  | .c0p000001 => 56
  | .c0p00001 => 56
  | .c0p0001 => 56
  | .c0p001 => 56
  | .c0p010 => 56
  | .c0p011 => 56
  | .c0p10 => 56
  | .c0p11 => 56
  | .c1p000000 => 59
  | .c1p000001 => 59
  | .c1p00001 => 59
  | .c1p0001 => 59
  | .c1p001 => 59
  | .c1p010 => 59
  | .c1p011 => 59
  | .c1p10 => 59
  | .c1p11 => 59
  | .c2p000000000 => 3
  | .c2p000000001 => 3
  | .c2p00000001 => 3
  | .c2p0000001 => 3
  | .c2p000001 => 3
  | .c2p00001 => 3
  | .c2p0001 => 3
  | .c2p001 => 3
  | .c2p01 => 3
  | .c2p1 => 3
  | .c3p000000000 => 3
  | .c3p000000001 => 3
  | .c3p00000001 => 3
  | .c3p0000001 => 3
  | .c3p000001 => 3
  | .c3p00001 => 3
  | .c3p0001 => 3
  | .c3p001 => 3
  | .c3p01 => 3
  | .c3p1 => 3

theorem ratios (l : Leaf) : ceiling l * thresholdDen l ≤ degreeMultiplier l * thresholdNum l := by
  cases l <;> decide

#print axioms W113.WitnessDualScores.leaf_bound
#print axioms W113.WitnessDualScores.ratios
end W113.WitnessDualScores
