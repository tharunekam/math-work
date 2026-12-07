module

public import Init

@[expose] public section

namespace Erdos41.TernaryBlockSix

/-- Digits listed with the least significant coordinate first. -/
def words : Nat → List Nat
  | 0 => [0]
  | m+1 => (words m).map (fun x => 3*x) ++ (words m).map (fun x => 3*x+1)

def halves (m : Nat) : List Nat :=
  if m=6 then [344,143,103,199,113,143,156,200,130,139,144,141,184,123,138,219,165,126,121,159,152,129,132,156,189,142,130,134,170,110,129,237]
  else if m=5 then [561,273,218,365,254,273,296,384,296,272,272,290,344,242,264,396]
  else List.replicate (2^(m-1)) 1

def weights (m : Nat) : List Nat := halves m ++ (halves m).reverse

def radix : Nat := 79228162514264337593543950336

/-- Binary powering, using twelve bits for every coefficient index in these cases. -/
def powerAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k+1, b, n => if n=0 then 1 else
      (if n%2=0 then 1 else b) * powerAux k (b*b) (n/2)

def place (i : Nat) : Nat := powerAux 12 radix i

/-- Each coefficient needs fewer than 96 bits through degree six. -/
def packed (m : Nat) : Nat :=
  ((weights m).zipWith (fun w x => w * place x) (words m)).sum

def coefficient (z i : Nat) : Nat := z / place i % radix

def energy (m : Nat) : Nat :=
  coefficient ((packed m)^6) (3*((3^m-1)/2))

def potentialAtLeast (m bound : Nat) : Bool :=
  let z := (packed m)^5
  (words m).all (fun x => decide (bound ≤ coefficient z (3^m-1+x)))

def emin : Nat := 1400073891847057893160
def cmin : Nat := 139926813960615415

theorem short_blocks : [1,2,3,4,5].all (fun m => decide (3^m*energy m < (weights m).sum^6)) = true := by
  decide +kernel

theorem six_energy : energy 6 = emin := by decide +kernel

theorem six_potential : potentialAtLeast 6 cmin = true := by decide +kernel

theorem six_gain : 1000*3^6*cmin^6 > 1017*emin^5 := by decide +kernel

end Erdos41.TernaryBlockSix

#print axioms Erdos41.TernaryBlockSix.short_blocks
#print axioms Erdos41.TernaryBlockSix.six_energy
#print axioms Erdos41.TernaryBlockSix.six_potential
#print axioms Erdos41.TernaryBlockSix.six_gain

