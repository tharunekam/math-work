module
prelude
public import SparseTripleHash
public import Init.Data.List.Erase
public import Init.Data.Fin.Basic

@[expose] public section
namespace Erdos41.SixTransverseTwentyFour

def row : List Nat := [15921993,17313091,29768129,37383442,38773706,40856199,42935372,43615115,48464006,50534037,51238740,60235993,62305988,74072145,76154626,76157974,78237957,81703240,84469646,90688015,91385232,101083864,108694999,110083603]

def palette : Fin 6 → List Nat
  | 0 => [2774734,13851986,24929238,27703920,30467864,41534274,44319798,47072900,52611526,58150152,69227404,91381908]
  | 1 => [10382541,11766157,14533389,17300621,31169203,40854515,54701517,57468749,60235981,61619597,69921293,74072141]
  | 2 => [15230606,21462287,27693968,31136773,33925649,34622842,46389011,47086204,49831816,59549566,65781247,71315735]
  | 3 => [2069995,24915886,25623937,33239234,35298439,40854531,48469828,50529033,63700422,65759627,73374924,94161610]
  | 4 => [5548614,9701956,13855298,15931969,33215946,46389845,47752643,52619858,65079884,67156555,71309897,75463239]
  | 5 => [11067248,15918633,36688703,37381758,38767868,40153978,58844883,60230993,61617103,62310158,66468488,68547653]

def stride : Fin 6 → Nat
  | 0 => 5538626
  | 1 => 1383616
  | 2 => 6231681
  | 3 => 7615297
  | 4 => 2076671
  | 5 => 693055

def hash (s : Nat) : Nat :=
  let u := s % 832
  let v := (s / 832) % 832
  let w := (s / (832*832) - u - 2*v) / 4
  u%26 + 26*(v%26) + 676*(w%26)

def gap (x y : Nat) : Nat := (x-y)+(y-x)

def neighbors (i : Fin 6) (x : Nat) : List Nat :=
  row.filter (fun y => (palette i).contains (gap x y))

def residues (i : Fin 6) : List Nat :=
  ((palette i).flatMap (fun d => [d%(stride i),((stride i)-d%(stride i))%(stride i)])).eraseDups

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- Every unordered triple of the 24 actual integer sites has a distinct sum. -/
theorem ordinary : PrefixTransplant.B3 (fun x => x∈row) :=
  SparseTripleHash.b3_of_pass row hash (by decide +kernel)

end Erdos41.SixTransverseTwentyFour
#print axioms Erdos41.SixTransverseTwentyFour.ordinary
