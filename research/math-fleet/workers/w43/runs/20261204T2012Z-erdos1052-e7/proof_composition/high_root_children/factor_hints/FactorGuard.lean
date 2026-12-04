import SevenHighStrongData

/-! A proper-divisor sieve for the already enumerated prime-17 subtree.
A true composite test carries an actual divisor strictly between one and the candidate.
The seven constants are generated hints and need no trusted primality assumptions. -/

set_option autoImplicit false
namespace SevenHigh.FactorPilot
open SevenHigh

def factorHint (k : Nat) : Nat := (if k < 3 then (if k < 1 then 105 else (if k < 2 then 9077185400887290235477162340094693286402593467927971707332381340547902846404622466588285562757080353959159754986002953781210235473101640579263665753275687688291306554193437319904689175929137731749500284491852228897361020859563364200519245083540925389393724461738264851825336032205 else 4887577681581669208853074029275497091935532014290321656563090413799314429007607108853778727332292796499488714304721654939253525602994919134107484966867728542826343540545868656146981572888814110893546817612877906427925524528984172314717795663460767952735)) else (if k < 5 then (if k < 4 then 339144095484018082814919124267191339344308985823834480811095789369431100682986476307194742196216090531590561088250777764585000049171885577193814339860461329992598249870037977616081453474297267591200006067165203577943386906575077698778331533598233463596144520285544638016342526983947375729713328865091929281871136296746675162638803991535 else 1740048491972446309531348334687460824069847969647487007570871289143049939309974371301665963299178275427953962591003138076292387578859188904497255897208092229415283083322244030468551056738227132534878627057277193467753586278332113603331205676028569203348104793515) else (if k < 6 then 6376230010492811656335986710801947924546605444361230342063447312633664933801620312194976251221799712827421914253446966049308156527012365423870845587286855115022099425694080291957153334493621539414909115670983615105176861273179003925495329892882149035774572393695371300848927494285 else 13790865)))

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
