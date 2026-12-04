import SevenArith
import FermatCore

/-!
# Executable definitions for SevenHigh

Moved without changing declaration bodies from the verified source
SHA-256 cdc5ee5da026e55fcd1f8daac0471b3b326da41e7264cce51ae5d128c5dfed23. Original adaptation credits
@nocluetoday's PR #52334, head 437342f54bc5f1b4e2771b7175215298c7bbe742.
The mathematical soundness theorems remain in the companion module.
-/

set_option autoImplicit false

local notation "ℕ" => Nat

namespace SevenHigh

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

def comp (p : ℕ) : Bool := SevenArith.comp p || Row6.FermatComposite.composite235 p

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 547 && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 2187 * Pi) (2188 * S)

def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 8 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 8 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 8 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 8 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 8 == 0 then 4 else if (3 ^ 6 * S) % 3 ^ 8 == 0 then 5 else if (3 ^ 7 * S) % 3 ^ 8 == 0 then 6 else 7

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

def reserveOk (X : List ℕ) (S : ℕ) : Bool :=
  S % 2187 == 0 && !(X.any fun p => p % 3 == 2 && p % 2097152 == 1)

def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)

def seedResidues (p : ℕ) : Bool := p % 3 == 2 && p % 2097152 == 1

def allowedPowers (free : Bool) (N U w : ℕ) : List ℕ :=
  if free then powerRange N U w else
    let p := 2 * w - 1
    if decide (N ≤ p ∧ p < U) && seedResidues p then [p] else []

def rangeCandidates (hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 8).filter (fun j => (3 ^ j * S) % 3 ^ 8 != 0)).flatMap fun j =>
    let free := hasSeed || (3 ^ j * S) % 2187 != 0
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => allowedPowers free N U (3 ^ j * d)

def fastSkip (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || comp p

def firstAt (bound : ℕ) (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => bound
  | p :: ps => if pred p then min p (firstAt bound pred ps) else firstAt bound pred ps

def noOpen (O : List ℕ) (p : ℕ) : Bool := O.all (fun c => (p+1) % c != 0)

def possibleRoots (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) (opens X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p

def anchorCut (xs : List ℕ) (V c : ℕ) : ℕ := firstAt V (fun p => (p+1) % c == 0) xs

def threeCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 == 0) xs

def twoCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 != 0) xs

def precProd (W : List ℕ) : ℕ := (W.map (fun w => w-1)).prod

def classWeights (xs O : List ℕ) (V E : ℕ) : List ℕ :=
  O.map (anchorCut xs V) ++ List.replicate E (threeCut xs O V)

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*succProd W*(t+1))
    (2*2^256*2187*X.prod*precProd W*(t-3))

inductive SharpCert where
  | cut
  | node (bound window : ℕ) (children : List (ℕ × SharpCert))

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := opens X
    let S := succProd X
    let Z := X.prod
    sharpOk X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => sharpCheck holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenHigh

#print axioms SevenHigh.SharpCert

#print axioms SevenHigh.sharpCheck
