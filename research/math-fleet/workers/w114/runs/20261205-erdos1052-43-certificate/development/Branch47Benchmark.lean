import MathFleet.W114.Forest47
import MathFleet.W114.Branch47Data

/-! Topologically ordered local derivations for the 369516-state 47 branch. -/

namespace MathFleet.W114.Branch47Upper

open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree
open MathFleet.W114.Branch47Data

private def factors : Array ℕ := #[127,43,131071,61,751,47,8191,5503,13,524287,103,1951,16381,12241,154591,151,1663,4831,607,823,6007,1048573,19423,262111,9661,1048447,6143,383,15607,191,487,19,15583,391711,6121,783421,4194271,31231,499423,13183,249727,499711,6152191,3061,26161,2473453,770047,1236727,155383,1213,524221,1531,1397761,2795521,3571,7995391,3301,210943,388111,97927,24481,26407,1685503,52201,58367,572311,257,761,911,1117,4111,20983,24571,33023,48767,190753,33548287,33554167,67108351,113,563,617,1523,2063,8221,15493,52321,106291,116537,251263,699007,1572607,2096893,6267367,1031,6091,28387,66047,79103,101293,115823,147073,263071,374783,405781,3135487,3995647,12535807,16777183,31,281,2927,4937,4943,9011,9887,9931,26573,39503,39551,50647,52813,58271,98047,116447,154723,167863,183487,195967,233083,283111,288383,366787,457087,500953,566911,783487,786431,1178641,1566847,1568767,1994623,2113471,2289247,3145721,3340927,3405823,6681511,8999383,13394431,14941951,25161727,127860223,200555743,257239111]

private def resolve (ids : List ℕ) : List ℕ :=
  ids.map fun i => (factors[i]?).getD 0

private def node (l c e : ℕ) (ids : List ℕ) : Node :=
  let xs := resolve ids
  ⟨l, xs.foldl max 0, c, 2^e, xs⟩

private def zeroState (l e : ℕ) (ids : List ℕ) : State :=
  let s := node l 0 e ids
  (s.level, s.lower, s.scale, s.factors)

private def z (l e : ℕ) (ids : List ℕ) (zs : List ZeroCut) (prior : ℕ) (p q : Position)
    (pass : (runZero (zeroState l e ids) zs packet prior p).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : ZeroCut :=
  ⟨⟨_, verifyZeroChunk _ zs packet prior p pass⟩, q⟩

private def m (l c e : ℕ) (ids : List ℕ) (zs : List ZeroCut) (ps : List PositiveCut)
    (prior : ℕ) (p q : Position)
    (pass : (runMixed zs ps packet l (node l c e ids).lower c (2^e) (resolve ids) prior p).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : PositiveCut :=
  ⟨node l c e ids, verifyMixedChunk _ zs ps packet prior p pass, q⟩

private def v0 := z 39 45 [20,79,10,1,11] [] 8192 ⟨3548,186,765,791⟩ ⟨6372,250,1383,1408⟩
private def v19 := m 34 1 112 [0,20,22,2,41,9,135] [] [] 1237442 ⟨76424,3748,16445,16464⟩ ⟨77943,3872,16775,16775⟩
theorem benchmark_0 : StateValid v0.certified.state := v0.certified.proof
theorem benchmark_19 : Goal v19.root := v19.proof

end MathFleet.W114.Branch47Upper
