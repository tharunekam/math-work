import SevenFixedData

/-! Exact computational staging of SevenFixedStrong, observed source SHA-256
0722818a30c08ec7d3ea4a88bca40b6f20102548eb79fb5dfd34a7ac70f86904. Mathematical source remains untouched;
this module contains no Strong soundness claim. Adaptation provenance follows
SevenFixed and @nocluetoday's open-math-agents PR #52334. -/

set_option autoImplicit false
local notation "ℕ" => Nat
open SevenFixed
namespace SevenFixedStrong

def classNumerator (xs O : List ℕ) (V E : ℕ) : ℕ :=
  succProd (O.map (anchorCut xs V)) * (2 * (threeCut xs O V + 1)) ^ E

def classDenominator (xs O : List ℕ) (V E : ℕ) : ℕ :=
  precProd (O.map (anchorCut xs V)) * (2 * threeCut xs O V - 1) ^ E

def sharpOk {anchor : ℕ} (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots (anchor := anchor)) X L V
  let O := (opens (anchor := anchor)) X
  let A := classNumerator xs O V (ledgerLeft X)
  let D := classDenominator xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))

def sharpCheck {anchor : ℕ} (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens (anchor := anchor)) X
    let S := succProd X
    let Z := X.prod
    (sharpOk (anchor := anchor)) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck (anchor := anchor)) holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenFixedStrong

#print axioms SevenFixedStrong.sharpCheck
