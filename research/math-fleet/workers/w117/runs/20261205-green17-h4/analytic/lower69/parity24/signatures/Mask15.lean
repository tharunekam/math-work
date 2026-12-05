import Init

/-! Fifteen original blue progressions distinguish the two sparse parity signatures. -/
namespace Green17Signature15

def rows : List (Nat × Nat) := [(0,1),(261,1),(2,17),(4,17),(3,17),(42,13),(0,17),(0,13),(1,17),(27,13),(28,13),(63,11),(5,17),(71,11),(30,1)]

def row (i : Fin 15) : Nat × Nat := rows[i.val]!

def hit (g : Nat → Bool) (side : Nat) (i : Fin 15) : Bool :=
  (List.range 17).any fun j =>
    let z := (row i).1+j*(row i).2
    decide (z%2=side) && g (z/2)

def Below (g : Nat → Bool) (side mask : Nat) : Prop :=
  ∀ i : Fin 15, hit g side i=true → mask.testBit i.val=true

def Miss (a b : Nat) : Bool :=
  (List.range 15).any fun i => !a.testBit i && !b.testBit i

def oddMasks : List Nat := [938,1718,1788,2506,2670,2674,2808,2924,2932,3814,3828,3916,3922,4052,5834,6734,6742,6753,6836,7750,7772,7916,8494,8541,9578,9681,10044,10453,10666,10972,10986,11346,11628,11636,11713,11798,11900,11907,11910,11914,11949,12120,12132,12224,12636,13048,13098,13156,13260,13932,14008,14442,14457,14626,14972,15084,15260,15276,15420,15557,15572,15909,15924,16104,16597,16953,17396,17857,17898,18094,18117,18150,18164,18258,18416,18586,18674,18782,18998,19094,19180,19430,19513,19606,19689,19882,19906,20073,20076,20296,20638,20700,21225,21628,22146,22188,22241,22277,22830,22874,22876,23090,23100,23214,23270,23272,23441,23781,23786,23788,23796,24032,24176,24204,24212,24229,24368,24516,24761,24973,25166,25170,25266,25318,25385,25402,25428,25709,25714,25826,25906,26044,26070,26076,26158,26217,26236,26258,26278,26282,26352,26410,26530,26533,26552,26604,26794,26841,26844,27036,27352,27368,27380,27420,27460,27472,27522,27545,27568,27722,27753,27794,27814,27817,27853,27857,27877,27884,27896,27917,27922,27932,27988,28002,28016,28038,28041,28042,28066,28088,28120,28136,28252,28290,28301,28348,28361,28364,28372,28436,28588,28956,29156,29354,29420,29612,29636,29932,29937,30116,30236,30305,30314,30484,30540,30596,30961,30964,30968,31278,31340,31384,31400,31425,31472,31492,31506,31544,31632,31856,31881,31906,31960,31969,32036,32144,32168,32204,32300,32360,32432,32456,32464,32484,32528]
def ev0 : List Nat := [341,938,1274,2524,2861,2950,2969,3482,3572,3642,3738,3900]
def ev1 : List Nat := [3940,3985,3996,4012,4274,4796,5809,6332,6556,6577,6705,7136]
def ev2 : List Nat := [7197,7452,7672,7685,8033,8048,8073,8120,8805,8885,9185,10118]
def ev3 : List Nat := [10196,10865,11256,11299,11529,11553,11694,11698,11708,11720,11864,11890]
def ev4 : List Nat := [11944,12082,12172,12194,12621,12636,12701,12744,13896,14288,14304,14486]
def ev5 : List Nat := [15046,15076,15300,15312,15442,15498,15696,15745,15778,15812,15928,15952]
def ev6 : List Nat := [16028,16258,16280,16320,17190,17340,17892,17973,18345,18598,18669,18826]
def ev7 : List Nat := [18981,19313,19377,19433,19448,19610,19708,19896,19981,20137,20145,20152]
def ev8 : List Nat := [20252,20268,20273,20668,21049,21169,21346,21554,21677,21857,22008,22065]
def ev9 : List Nat := [22188,22356,22456,22512,22581,22744,22814,22876,22904,23160,23224,23280]
def ev10 : List Nat := [23320,23396,23408,23488,23580,23694,23864,23954,23960,24176,24216,24256]
def ev11 : List Nat := [24450,24456,24481,24814,24837,24956,24998,25129,25433,25457,25505,26010]
def ev12 : List Nat := [26050,26226,26348,26456,26484,26561,26805,26868,27209,27233,27270,27313]
def ev13 : List Nat := [27512,27628,27701,27797,27801,27809,27836,27884,28186,28225,28276,28305]
def ev14 : List Nat := [28356,28428,28472,28488,28546,28656,28872,28917,29041,29089,29172,29221]
def ev15 : List Nat := [29244,29297,29345,29377,29489,29556,29632,29756,29816,29852,29937,29940]
def ev16 : List Nat := [30040,30068,30136,30160,30241,30290,30420,30436,30520,30529,30576,30610]
def ev17 : List Nat := [30626,31168,31288,31344,31553,31558,31572,31789,31816,31877,31916,31928]
def ev18 : List Nat := [32044,32136,32268,32274,32326,32354,32393,32520,32608,32692]
def evenMasks : List Nat := ev0 ++ ev1 ++ ev2 ++ ev3 ++ ev4 ++ ev5 ++ ev6 ++ ev7 ++ ev8 ++ ev9 ++ ev10 ++ ev11 ++ ev12 ++ ev13 ++ ev14 ++ ev15 ++ ev16 ++ ev17 ++ ev18
def good (e : Nat) : Bool := oddMasks.all (Miss e)

theorem rows_fit (i : Fin 15) : 0<(row i).2 ∧ (row i).1+16*(row i).2<278 := by
  have all : ∀ k : Fin 15, 0<(row k).2 ∧ (row k).1+16*(row k).2<278 := by decide +kernel
  exact all i

theorem partitions (f : Nat → Bool)
    (original : ∀ a d : Nat, 0<d → a+16*d<278 → ∃ j : Nat, j<17 ∧ f (a+j*d)=true)
    (i : Fin 15) : hit (fun k => f (2*k)) 0 i=true ∨ hit (fun k => f (2*k+1)) 1 i=true := by
  obtain ⟨pos,fit⟩ := rows_fit i
  obtain ⟨j,lim,red⟩ := original _ _ pos fit
  let z := (row i).1+j*(row i).2
  change f z=true at red
  have mod : z%2=0 ∨ z%2=1 := by omega
  rcases mod with even|odd
  · left
    apply List.any_eq_true.mpr
    refine ⟨j,List.mem_range.mpr lim,?_⟩
    change decide (z%2=0) && f (2*(z/2))=true
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true even,by rwa [show 2*(z/2)=z by omega]⟩
  · right
    apply List.any_eq_true.mpr
    refine ⟨j,List.mem_range.mpr lim,?_⟩
    change decide (z%2=1) && f (2*(z/2)+1)=true
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true odd,by rwa [show 2*(z/2)+1=z by omega]⟩

def Outside (g : Nat → Bool) (side mask : Nat) : Prop :=
  ∃ i : Fin 15, mask.testBit i.val=false ∧ hit g side i=true

theorem below_of_no_outside (family : List Nat) (g : Nat → Bool) (side : Nat)
    (no : ¬(∀ m∈family, Outside g side m)) : ∃ m∈family, Below g side m := by
  apply Classical.byContradiction
  intro fail
  apply no
  intro m member
  apply Classical.byContradiction
  intro outside
  apply fail
  refine ⟨m,member,?_⟩
  intro i hitRow
  cases v : m.testBit i.val
  · exact (outside ⟨i,v,hitRow⟩).elim
  · rfl

#print axioms partitions
#print axioms below_of_no_outside
end Green17Signature15
