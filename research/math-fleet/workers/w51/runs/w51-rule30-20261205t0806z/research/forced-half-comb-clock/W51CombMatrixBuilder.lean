import W51CombMatrixSparse
namespace W51.CombMatrix

private def mask (p : Nat) := cap p - 1
private def tile (p k v : Nat) := v * (mask p / mask k)

/-- Inclusive temporal prefix XOR. Each doubling incorporates the next block
of earlier ticks. The result is checked independently by the cyclic wave equations. -/
private def scan (p input : Nat) : Nat → Nat
  | 0 => input
  | j+1 =>
    let v := scan p input j
    v ^^^ ((v <<< cap j) &&& mask p)

private def makeCols (P init g1 g2 : Nat) : Nat → Nat × Nat × List Nat
  | 0 => (g1,g2,[])
  | j+1 =>
    let (a,b,prev) := makeCols P init g1 g2 j
    let exclusive := ((scan P (a ||| b) (Nat.log2 P+1)) <<< 1) &&& mask P
    let v := if init.testBit j then exclusive ^^^ mask P else exclusive
    (v,a,v::prev)

private def dimensions : List (Nat × Nat) := [
  (25,7168),
  (8,224),
  (34,229376),
  (10,448),
  (12,448),
  (20,14336),
  (8,448),
  (8,448),
  (20,3584),
  (18,1792),
  (32,229376),
  (44,3670016),
  (44,7340032),
  (26,114688),
  (34,1835008),
  (18,7168),
  (18,7168),
  (38,917504)]

def build (e : Nat) : Tape :=
  let (w,P) := dimensions.getD e (0,0)
  let init := cap e
  let g1 := tile P 28 gate1Pattern
  let g2 := tile P 28 gate2Pattern
  let cols := (makeCols P init g1 g2 w).2.2.reverse
  ⟨P,w,init,g1,g2,tile P 2 2,tile P 2 1,tile P 7 1,cols⟩

end W51.CombMatrix
