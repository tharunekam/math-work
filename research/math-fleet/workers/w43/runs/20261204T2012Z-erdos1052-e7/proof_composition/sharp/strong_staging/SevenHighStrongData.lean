import SevenHighData

/-! Exact computational staging of SevenHighStrong, observed source SHA-256
ccdcf996fb34ffd0757cda26470212429a59cac52a172b22e311232f2d7fdde8. Mathematical source remains untouched;
this module contains no Strong soundness claim. Adaptation provenance follows
SevenHigh and @nocluetoday's open-math-agents PR #52334. -/

set_option autoImplicit false
local notation "ℕ" => Nat
open SevenHigh
namespace SevenHighStrong

def threeCapacity (X : List ℕ) : ℕ :=
  if X.any seedResidues then ledgerLeft X else ledgerLeft X - 1

def classNumerator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  succProd (O.map (anchorCut xs V)) *
    (2 * (threeCut xs O V + 1)) ^ threeCapacity X

def classDenominator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  precProd (O.map (anchorCut xs V)) *
    (2 * threeCut xs O V - 1) ^ threeCapacity X

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens) X
    let S := succProd X
    let Z := X.prod
    (sharpOk) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck) holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenHighStrong

#print axioms SevenHighStrong.sharpCheck
