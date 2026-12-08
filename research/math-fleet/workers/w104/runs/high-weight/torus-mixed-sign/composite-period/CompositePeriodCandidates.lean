import PackedWitness

/- Research-only concrete candidates; no official filing. -/

namespace MathFleet.W104.CompositePeriod10
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 10 9 2 11 (2^10) = 2 := by decide +kernel

-- s=33, e=4, period=1023
def points0 : List Nat := [163, 162, 292, 293, 825, 824]
def inverse0 : Nat → Nat := invAt [(1,1),(390,618),(391,965),(540,790),(541,659),(922,272),(923,440)]
theorem witness0 : 6 ≤ diffUnif 10 433 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 10 9 10 433 31 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

-- s=33, e=5, period=1023
def points1 : List Nat := [492, 493, 29, 28, 903, 902]
def inverse1 : Nat → Nat := invAt [(1,1),(496,475),(497,119),(618,390),(619,964),(922,272),(923,440)]
theorem witness1 : 6 ≤ diffUnif 10 929 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 10 9 10 929 467 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1

-- s=33, e=7, period=1023
def points2 : List Nat := [10, 11, 476, 477, 343, 342]
def inverse2 : Nat → Nat := invAt [(1,1),(138,744),(139,993),(348,906),(349,419),(470,486),(471,688)]
theorem witness2 : 6 ≤ diffUnif 10 898 := by
  have h : (points2).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 10 9 10 898 906 points2 inverse2
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness2

-- s=33, e=8, period=1023
def points3 : List Nat := [535, 534, 313, 312, 799, 798]
def inverse3 : Nat → Nat := invAt [(1,1),(264,661),(265,94),(550,946),(551,329),(814,837),(815,960)]
theorem witness3 : 6 ≤ diffUnif 10 371 := by
  have h : (points3).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 10 9 10 371 156 points3 inverse3
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness3

-- s=33, e=13, period=1023
def points4 : List Nat := [663, 662, 456, 457, 475, 474]
def inverse4 : Nat → Nat := invAt [(1,1),(18,802),(19,214),(844,1005),(845,51),(862,417),(863,260)]
theorem witness4 : 6 ≤ diffUnif 10 805 := by
  have h : (points4).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 10 9 10 805 266 points4 inverse4
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness4

-- s=33, e=14, period=1023
def points5 : List Nat := [492, 493, 38, 39, 1000, 1001]
def inverse5 : Nat → Nat := invAt [(1,1),(458,655),(459,713),(516,2),(517,1017),(974,860),(975,57)]
theorem witness5 : 6 ≤ diffUnif 10 278 := by
  have h : (points5).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 10 9 10 278 130 points5 inverse5
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness5
end MathFleet.W104.CompositePeriod10

namespace MathFleet.W104.CompositePeriod52
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 52 9 2 53 (2^52) = 2 := by decide +kernel

-- s=53, e=23, period=3556769739
def points0 : List Nat := [307313266267566, 307313266267567, 782074161035755, 782074161035754, 1098358610046726, 1098358610046727]
def inverse0 : Nat → Nat := invAt [(1,1),(318555011143404,1411718905208335),(318555011143405,1012176244156990),(828535578802856,1667934412626024),(828535578802857,2459152035984910),(1073351629761604,3782936631203385),(1073351629761605,2367379161017007)]
theorem witness0 : 6 ≤ diffUnif 52 2751463382 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 52 9 52 2751463382 515986474974629 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.CompositePeriod52

namespace MathFleet.W104.CompositePeriod60
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 60 3 2 61 (2^60) = 2 := by decide +kernel

-- s=61, e=11, period=65498251203
def points0 : List Nat := [493391369050336816, 493391369050336817, 759983057150496989, 759983057150496988, 894576762445836031, 894576762445836030]
def inverse0 : Nat → Nat := invAt [(1,1),(497133476104011298,598545750915527252),(497133476104011299,289042296695819482),(770902809734938830,108998996193558676),(770902809734938831,240581070812621379),(888581619289980652,383728093600381480),(888581619289980653,515753737437798286)]
theorem witness0 : 6 ≤ diffUnif 60 59055800264 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 60 3 60 59055800264 400913820504373683 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.CompositePeriod60

namespace MathFleet.W104.CompositePeriod12
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 12 9 2 13 (2^12) = 2 := by decide +kernel

-- s=65, e=4, period=4095
def points0 : List Nat := [3005, 3004, 800, 801, 2045, 2044]
def inverse0 : Nat → Nat := invAt [(1,1),(1244,2404),(1245,1422),(2204,1437),(2205,227),(3136,2932),(3137,1623)]
theorem witness0 : 6 ≤ diffUnif 12 1889 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 1889 1523 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

-- s=65, e=6, period=4095
def points1 : List Nat := [1128, 1129, 966, 967, 1088, 1089]
def inverse1 : Nat → Nat := invAt [(1,1),(40,3922),(41,2842),(1926,1089),(1927,3790),(1966,2979),(1967,4080)]
theorem witness1 : 6 ≤ diffUnif 12 1826 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 1826 1258 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1

-- s=65, e=9, period=4095
def points2 : List Nat := [1226, 1227, 604, 605, 2998, 2999]
def inverse2 : Nat → Nat := invAt [(1,1),(1686,3416),(1687,3124),(2538,202),(2539,3490),(3964,1462),(3965,3546)]
theorem witness2 : 6 ≤ diffUnif 12 3779 := by
  have h : (points2).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 3779 203 points2 inverse2
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness2

-- s=65, e=11, period=4095
def points3 : List Nat := [2538, 2539, 3543, 3542, 226, 227]
def inverse3 : Nat → Nat := invAt [(1,1),(1084,2311),(1085,3296),(2312,3040),(2313,3882),(3380,1055),(3381,3315)]
theorem witness3 : 6 ≤ diffUnif 12 3716 := by
  have h : (points3).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 3716 3432 points3 inverse3
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness3

-- s=65, e=16, period=4095
def points4 : List Nat := [1191, 1190, 2951, 2950, 3445, 3444]
def inverse4 : Nat → Nat := invAt [(1,1),(1778,2344),(1779,1593),(2514,3892),(2515,3924),(3872,702),(3873,3068)]
theorem witness4 : 6 ≤ diffUnif 12 1511 := by
  have h : (points4).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 1511 1768 points4 inverse4
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness4

-- s=65, e=19, period=4095
def points5 : List Nat := [800, 801, 4003, 4002, 1899, 1898]
def inverse5 : Nat → Nat := invAt [(1,1),(1098,3247),(1099,3621),(2248,2913),(2249,3483),(3202,2982),(3203,3142)]
theorem witness5 : 6 ≤ diffUnif 12 3464 := by
  have h : (points5).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 3464 1427 points5 inverse5
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness5

-- s=65, e=24, period=4095
def points6 : List Nat := [1258, 1259, 2029, 2028, 793, 792]
def inverse6 : Nat → Nat := invAt [(1,1),(774,3926),(775,238),(1268,3087),(1269,404),(2034,1663),(2035,2395)]
theorem witness6 : 6 ≤ diffUnif 12 1259 := by
  have h : (points6).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 1259 3360 points6 inverse6
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness6

-- s=65, e=29, period=4095
def points7 : List Nat := [3534, 3535, 951, 950, 3043, 3042]
def inverse7 : Nat → Nat := invAt [(1,1),(1580,2158),(1581,3444),(2132,2107),(2133,2194),(3704,2526),(3705,1356)]
theorem witness7 : 6 ≤ diffUnif 12 3149 := by
  have h : (points7).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 3149 165 points7 inverse7
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness7
end MathFleet.W104.CompositePeriod12

namespace MathFleet.W104.CompositePeriod48
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 48 131079 2 49 (2^48) = 2 := by decide +kernel

-- s=97, e=22, period=1627389855
def points0 : List Nat := [110389318289126, 110389318289127, 123602669955628, 123602669955629, 187080087659720, 187080087659721]
def inverse0 : Nat → Nat := invAt [(1,1),(22043804757194,43608879356644),(22043804757195,124026375808008),(226791422812718,202162430578955),(226791422812719,218380712302268),(240035103706852,18608834294942),(240035103706853,161959025034537)]
theorem witness0 : 6 ≤ diffUnif 48 620756954 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 48 131079 48 620756954 178892373294079 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.CompositePeriod48

namespace MathFleet.W104.CompositePeriod30
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 30 3 2 31 (2^30) = 2 := by decide +kernel

-- s=99, e=4, period=3243933
def points0 : List Nat := [703388591, 703388590, 207676928, 207676929, 50325748, 50325749]
def inverse0 : Nat → Nat := invAt [(1,1),(245305076,1025175551),(245305077,292852526),(629947822,392217138),(629947823,998973532),(722678618,774525334),(722678619,372797482)]
theorem witness0 : 6 ≤ diffUnif 30 1540048 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 1540048 450693268 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

-- s=99, e=5, period=3243933
def points1 : List Nat := [793557122, 793557123, 322914794, 322914795, 942439089, 942439088]
def inverse1 : Nat → Nat := invAt [(1,1),(392217138,629947822),(392217139,998973533),(722678618,774525334),(722678619,372797482),(1014231400,436194502),(1014231401,1022783447)]
theorem witness1 : 6 ≤ diffUnif 30 3145631 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 3145631 619369659 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1

-- s=99, e=7, period=3243933
def points2 : List Nat := [301922834, 301922835, 639290316, 639290317, 110219170, 110219171]
def inverse2 : Nat → Nat := invAt [(1,1),(393164208,670678118),(393164209,859710648),(545981550,972988821),(545981551,804748593),(937701854,1051869840),(937701855,629393965)]
theorem witness2 : 6 ≤ diffUnif 30 3112864 := by
  have h : (points2).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 3112864 859710648 points2 inverse2
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness2

-- s=99, e=8, period=3243933
def points3 : List Nat := [526513382, 526513383, 526364650, 526364651, 157820995, 157820994]
def inverse3 : Nat → Nat := invAt [(1,1),(4086540,184475169),(4086541,679855417),(369745060,278401798),(369745061,670452709),(372737960,474793783),(372737961,578088090)]
theorem witness3 : 6 ≤ diffUnif 30 1474514 := by
  have h : (points3).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 1474514 575322006 points3 inverse3
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness3

-- s=99, e=13, period=3243933
def points4 : List Nat := [773065371, 773065370, 758724939, 758724938, 1022783447, 1022783446]
def inverse4 : Nat → Nat := invAt [(1,1),(53294032,488342189),(53294033,773586200),(298800796,972117527),(298800797,187434244),(316826956,854392733),(316826957,11809329)]
theorem witness4 : 6 ≤ diffUnif 30 3014563 := by
  have h : (points4).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 3014563 535535067 points4 inverse4
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness4

-- s=99, e=14, period=3243933
def points5 : List Nat := [793557122, 793557123, 194494647, 194494646, 568466168, 568466169]
def inverse5 : Nat → Nat := invAt [(1,1),(246325882,165822846),(246325883,969870618),(618362932,1049368989),(618362933,774219284),(712366670,290113571),(712366671,181367471)]
theorem witness5 : 6 ≤ diffUnif 30 1376213 := by
  have h : (points5).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 1376213 949468931 points5 inverse5
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness5

-- s=99, e=19, period=3243933
def points6 : List Nat := [793557122, 793557123, 194494647, 194494646, 568466168, 568466169]
def inverse6 : Nat → Nat := invAt [(1,1),(246325882,165822846),(246325883,969870618),(618362932,1049368989),(618362933,774219284),(712366670,290113571),(712366671,181367471)]
theorem witness6 : 6 ≤ diffUnif 30 2916262 := by
  have h : (points6).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 2916262 979869812 points6 inverse6
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness6

-- s=99, e=20, period=3243933
def points7 : List Nat := [773065371, 773065370, 758724939, 758724938, 1022783447, 1022783446]
def inverse7 : Nat → Nat := invAt [(1,1),(53294032,488342189),(53294033,773586200),(298800796,972117527),(298800797,187434244),(316826956,854392733),(316826957,11809329)]
theorem witness7 : 6 ≤ diffUnif 30 1277912 := by
  have h : (points7).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 1277912 81401191 points7 inverse7
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness7

-- s=99, e=25, period=3243933
def points8 : List Nat := [526513382, 526513383, 526364650, 526364651, 157820995, 157820994]
def inverse8 : Nat → Nat := invAt [(1,1),(4086540,184475169),(4086541,679855417),(369745060,278401798),(369745061,670452709),(372737960,474793783),(372737961,578088090)]
theorem witness8 : 6 ≤ diffUnif 30 2817961 := by
  have h : (points8).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 2817961 782252202 points8 inverse8
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness8

-- s=99, e=26, period=3243933
def points9 : List Nat := [301922834, 301922835, 639290316, 639290317, 110219170, 110219171]
def inverse9 : Nat → Nat := invAt [(1,1),(393164208,670678118),(393164209,859710648),(545981550,972988821),(545981551,804748593),(937701854,1051869840),(937701855,629393965)]
theorem witness9 : 6 ≤ diffUnif 30 1179611 := by
  have h : (points9).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 1179611 672115717 points9 inverse9
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness9

-- s=99, e=28, period=3243933
def points10 : List Nat := [793557122, 793557123, 322914794, 322914795, 942439089, 942439088]
def inverse10 : Nat → Nat := invAt [(1,1),(392217138,629947822),(392217139,998973533),(722678618,774525334),(722678619,372797482),(1014231400,436194502),(1014231401,1022783447)]
theorem witness10 : 6 ≤ diffUnif 30 1146844 := by
  have h : (points10).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 1146844 1026245488 points10 inverse10
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness10

-- s=99, e=29, period=3243933
def points11 : List Nat := [703388591, 703388590, 207676928, 207676929, 50325748, 50325749]
def inverse11 : Nat → Nat := invAt [(1,1),(245305076,1025175551),(245305077,292852526),(629947822,392217138),(629947823,998973532),(722678618,774525334),(722678619,372797482)]
theorem witness11 : 6 ≤ diffUnif 30 2752427 := by
  have h : (points11).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 2752427 348625119 points11 inverse11
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness11

-- s=99, e=37, period=3243933
def points12 : List Nat := [703388591, 703388590, 207676928, 207676929, 50325748, 50325749]
def inverse12 : Nat → Nat := invAt [(1,1),(245305076,1025175551),(245305077,292852526),(629947822,392217138),(629947823,998973532),(722678618,774525334),(722678619,372797482)]
theorem witness12 : 6 ≤ diffUnif 30 2621359 := by
  have h : (points12).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 2621359 450693268 points12 inverse12
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness12

-- s=99, e=38, period=3243933
def points13 : List Nat := [793557122, 793557123, 322914794, 322914795, 942439089, 942439088]
def inverse13 : Nat → Nat := invAt [(1,1),(392217138,629947822),(392217139,998973533),(722678618,774525334),(722678619,372797482),(1014231400,436194502),(1014231401,1022783447)]
theorem witness13 : 6 ≤ diffUnif 30 983009 := by
  have h : (points13).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 983009 619369659 points13 inverse13
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness13

-- s=99, e=40, period=3243933
def points14 : List Nat := [301922834, 301922835, 639290316, 639290317, 110219170, 110219171]
def inverse14 : Nat → Nat := invAt [(1,1),(393164208,670678118),(393164209,859710648),(545981550,972988821),(545981551,804748593),(937701854,1051869840),(937701855,629393965)]
theorem witness14 : 6 ≤ diffUnif 30 950242 := by
  have h : (points14).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 950242 859710648 points14 inverse14
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness14

-- s=99, e=41, period=3243933
def points15 : List Nat := [526513382, 526513383, 526364650, 526364651, 157820995, 157820994]
def inverse15 : Nat → Nat := invAt [(1,1),(4086540,184475169),(4086541,679855417),(369745060,278401798),(369745061,670452709),(372737960,474793783),(372737961,578088090)]
theorem witness15 : 6 ≤ diffUnif 30 2555825 := by
  have h : (points15).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 2555825 575322006 points15 inverse15
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness15

-- s=99, e=46, period=3243933
def points16 : List Nat := [773065371, 773065370, 758724939, 758724938, 1022783447, 1022783446]
def inverse16 : Nat → Nat := invAt [(1,1),(53294032,488342189),(53294033,773586200),(298800796,972117527),(298800797,187434244),(316826956,854392733),(316826957,11809329)]
theorem witness16 : 6 ≤ diffUnif 30 851941 := by
  have h : (points16).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 851941 535535067 points16 inverse16
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness16

-- s=99, e=47, period=3243933
def points17 : List Nat := [793557122, 793557123, 194494647, 194494646, 568466168, 568466169]
def inverse17 : Nat → Nat := invAt [(1,1),(246325882,165822846),(246325883,969870618),(618362932,1049368989),(618362933,774219284),(712366670,290113571),(712366671,181367471)]
theorem witness17 : 6 ≤ diffUnif 30 2457524 := by
  have h : (points17).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 2457524 949468931 points17 inverse17
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness17
end MathFleet.W104.CompositePeriod30

namespace MathFleet.W104.CompositePeriod100
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 100 32769 2 101 (2^100) = 2 := by decide +kernel

-- s=101, e=10, period=113715890591104923
def points0 : List Nat := [795222477204369015769827863712, 795222477204369015769827863713, 1255241637201601231072652757871, 1255241637201601231072652757870, 413906077560071239584566210571, 413906077560071239584566210570]
def inverse0 : Nat → Nat := invAt [(1,1),(464971110288214851196763137998,1231267198020943977750092200635),(464971110288214851196763137999,530494059541174535720749371497),(866094550521803347057718262628,971443342509977987560661912676),(866094550521803347057718262629,271871745998138908610542606032),(1203557625048322425409161960618,399281114426912555754368071151),(1203557625048322425409161960619,803847364700807959419424217947)]
theorem witness0 : 6 ≤ diffUnif 100 50665495807918034 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 100 32769 100 50665495807918034 353279345328370655709223606466 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.CompositePeriod100

namespace MathFleet.W104.CompositePeriod36
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 36 513 2 37 (2^36) = 2 := by decide +kernel

-- s=109, e=33, period=28573587
def points0 : List Nat := [3803507212, 3803507213, 44841124702, 44841124703, 37859343236, 37859343237]
def inverse0 : Nat → Nat := invAt [(1,1),(11277105370,7255242021),(11277105371,68462362006),(35200913800,54539907559),(35200913801,58280075326),(45399779666,40124006365),(45399779667,57301737766)]
theorem witness0 : 6 ≤ diffUnif 36 24117155 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 36 513 36 24117155 19137161660 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.CompositePeriod36

namespace MathFleet.W104.CompositePeriod28
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 28 3 2 29 (2^28) = 2 := by decide +kernel

-- s=113, e=15, period=1851279
def points0 : List Nat := [98829996, 98829997, 81952353, 81952352, 130113844, 130113845]
def inverse0 : Nat → Nat := invAt [(1,1),(17201356,73097773),(17201357,152829125),(36005784,138273765),(36005785,14142434),(52633428,150701044),(52633429,108017284)]
theorem witness0 : 6 ≤ diffUnif 28 1720214 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 28 3 28 1720214 92182597 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.CompositePeriod28
