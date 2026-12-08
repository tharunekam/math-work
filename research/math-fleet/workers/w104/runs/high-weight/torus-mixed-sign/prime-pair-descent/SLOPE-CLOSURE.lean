import PackedWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

namespace MathFleet.W104.ClosedSlope12
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0
theorem model : packedPow 12 9 2 13 (2^12) = 2 := by decide +kernel
def points : List Nat := [3360,3361,2300,2301,2428,2429]
def inverse : Nat → Nat := invAt [(1,1),(1500,3527),(1501,2448),(1116,2470),(1117,59),(384,1820),(385,3048)]
theorem witness : 6 ≤ diffUnif 12 2456 := by
  have h : points.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 2456 3361 points inverse (by decide) (by decide) model (by decide +kernel)
#print axioms witness
end MathFleet.W104.ClosedSlope12

namespace MathFleet.W104.ClosedSlope18
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0
theorem model : packedPow 18 9 2 19 (2^18) = 2 := by decide +kernel
def points : List Nat := [218620,218621,30649,30648,69986,69987]
def inverse : Nat → Nat := invAt [(1,1),(205381,138799),(205380,51518),(148638,190489),(148639,15831),(91867,225099),(91866,735)]
theorem witness : 6 ≤ diffUnif 18 19417 := by
  have h : points.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 18 9 18 19417 735 points inverse (by decide) (by decide) model (by decide +kernel)
#print axioms witness
end MathFleet.W104.ClosedSlope18

namespace MathFleet.W104.ClosedSlope66
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0
theorem model : packedPow 66 9 2 67 (2^66) = 2 := by decide +kernel
def points : List Nat := [7897021673053030348,7897021673053030349,62786336648421663257,62786336648421663256,39660314271723443065,39660314271723443064]
def inverse : Nat → Nat := invAt [(1,1),(56115480112610174421,65164082661686184443),(56115480112610174420,8815559604644434478),(42366037810364634293,40283749828915570855),(42366037810364634292,34069048840410930921),(23144100971083018592,61931070526297460934),(23144100971083018593,415256192520416667)]
theorem witness : 6 ≤ diffUnif 66 1151051235193 := by
  have h : points.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 66 9 66 1151051235193 415256192520416667 points inverse (by decide) (by decide) model (by decide +kernel)
#print axioms witness
end MathFleet.W104.ClosedSlope66

namespace MathFleet.W104.ClosedSlope90
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0
theorem model : packedPow 90 134217729 2 91 (2^90) = 2 := by decide +kernel
def points : List Nat := [953623029827025645826504744,953623029827025645826504745,3038437321104269923090561,3038437321104269923090560,99898232598583030964031648,99898232598583030964031649]
def inverse : Nat → Nat := invAt [(1,1),(955442801447353130357422249,415360179340563822398256822),(955442801447353130357422248,953538372899680111376812705),(1013626709225046243369314440,149537472297316815719899111),(1013626709225046243369314441,1205884174977312019434510801),(96870716330945903090503713,754000912641003330721295532),(96870716330945903090503712,557762086577447409584020046)]
theorem witness : 6 ≤ diffUnif 90 2674012278751155 := by
  have h : points.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 90 134217729 90 2674012278751155 577745092301815357193189921 points inverse (by decide) (by decide) model (by decide +kernel)
#print axioms witness
end MathFleet.W104.ClosedSlope90

namespace MathFleet.W104.ClosedSlope102
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0
theorem model : packedPow 102 536870913 2 103 (2^102) = 2 := by decide +kernel
def points : List Nat := [2505978045637576878298396487204,2505978045637576878298396487205,117047691978104418222129291049,117047691978104418222129291048,207733943217228748199452092507,207733943217228748199452092506]
def inverse : Nat → Nat := invAt [(1,1),(2444762179520631779222247043341,2427874746399247006716326382940),(2444762179520631779222247043340,5048306719422054241667241054309),(2316951110674634202155610785407,2119123618196797590794147703560),(2316951110674634202155610785406,1861551308351003494621110525114),(308569746328047825898063148914,1633033639402589673292157251877),(308569746328047825898063148915,3551235634582594055899522394763)]
theorem witness : 6 ≤ diffUnif 102 1382605085602741657 := by
  have h : points.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 102 536870913 102 1382605085602741657 3551235634582594055899522394763 points inverse (by decide) (by decide) model (by decide +kernel)
#print axioms witness
end MathFleet.W104.ClosedSlope102

namespace MathFleet.W104.ClosedSlope138
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0
theorem model : packedPow 138 4194311 2 139 (2^138) = 2 := by decide +kernel
def points : List Nat := [36338705786812424980616754785098521689030,36338705786812424980616754785098521689031,98475995615301230251351802693476907223762,98475995615301230251351802693476907223763,88676911785432479335442442518342646798278,88676911785432479335442442518342646798279]
def inverse : Nat → Nat := invAt [(1,1),(112866321280331665855399919633191509733652,100175459189467503593780568079979187893871),(112866321280331665855399919633191509733653,196126941196442499442479115160454086462050),(124653858230227208325786458992375145573376,263792182825271872280560591009899726034233),(124653858230227208325786458992375145573377,76852731866220802601032656540545944707323),(12925481064408556975191418909059782712596,163595515365348717191446559258254075542769),(12925481064408556975191418909059782712597,43833447439569806605026287386077531359695)]
theorem witness : 6 ≤ diffUnif 138 164102235279720171175657 := by
  have h : points.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 138 4194311 138 164102235279720171175657 43833447439569806605026287386077531359695 points inverse (by decide) (by decide) model (by decide +kernel)
#print axioms witness
end MathFleet.W104.ClosedSlope138
