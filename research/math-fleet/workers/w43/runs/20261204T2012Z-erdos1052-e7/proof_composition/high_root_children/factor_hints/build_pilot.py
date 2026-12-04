"""Generate a small factor-product sieve and a paired, same-state kernel benchmark."""
import json
from pathlib import Path
root=Path(__file__).resolve().parent
model=json.loads((root/'factor_comparison.json').read_text())
products=model['bucket_products']
def tree(lo,hi):
    if hi-lo==1:
        return str(products[lo])
    mid=(lo+hi)//2
    return f'(if k < {mid} then {tree(lo,mid)} else {tree(mid,hi)})'
prefix='''import SevenHighStrongData

/-! A proper-divisor sieve for the already enumerated prime-17 subtree.
A true composite test carries an actual divisor strictly between one and the candidate.
The seven constants are generated hints and need no trusted primality assumptions. -/

set_option autoImplicit false
namespace SevenHigh.FactorPilot
open SevenHigh

'''
body=f'def factorHint (k : Nat) : Nat := {tree(0,len(products))}\n'
body+='''
def comp (p : Nat) : Bool :=
  SevenArith.comp p || (let d := Nat.gcd p (factorHint (p % 7))
    Nat.blt 1 d && Nat.blt d p && (p % d == 0))

def skip (known : List Nat) (S Z p : Nat) : Bool :=
  upOkA (p*Z) ((p+1)*S) || p == 3 || memB p known || comp p

def roots (X : List Nat) (L V : Nat) : List Nat :=
  (rangeCandidates (X.any seedResidues) (opens X) (succProd X) L V).filter (fun p =>
    decide (L ≤ p) && !skip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p)

def guard (X : List Nat) (L V : Nat) : Bool :=
  let xs := roots X L V
  let O := opens X
  let A := SevenHighStrong.classNumerator X xs O V
  let D := SevenHighStrong.classDenominator X xs O V
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))

def runCheck (holes : List (List Nat × Nat)) :
    Nat → List Nat → Nat → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := opens X
    let S := succProd X
    let Z := X.prod
    guard X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => skip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => runCheck holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenHigh.FactorPilot
#print axioms SevenHigh.FactorPilot.runCheck
'''
(root/'FactorGuard.lean').write_text(prefix+body)
samples=['ElevenP17C3161','ElevenP17C3027','ElevenP17C3070','ElevenP17C3114']
for selected in ['Baseline','Factor']:
    result='import FactorGuard\n\n'
    for name in samples:
        path=root.parent/f'eleven_after_seven/prime17/data/{name}.lean'
        source=path.read_text()
        source=source[source.index('set_option autoImplicit'):]
        source=source.replace('SevenHigh.ElevenLargeSibling.', f'SevenHigh.Sample{selected}.')
        if selected=='Factor':
            source=source.replace('SevenHighStrong.sharpCheck','SevenHigh.FactorPilot.runCheck')
        result+=source+'\n'
    (root/(selected+'Sample.lean')).write_text(result)
