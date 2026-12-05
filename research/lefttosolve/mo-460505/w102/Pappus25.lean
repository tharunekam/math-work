prelude
import Init.Data.Nat.Bitwise.Basic
import Init.Data.List.Basic

/-! Pappus obstructions in the 18 classified Steiner 2-(25,4,1) designs.
Each number in a block table is the bit mask of one complete four-point block.
The point labels 1 through 25 and the order of representatives are those in
V. Krčadinac's DESIGN file 2-25-4-1.des. -/
namespace Pappus25

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

structure Frame where
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat
  u : Nat
  v : Nat
  w : Nat

def different : List Nat → Bool
  | [] => true
  | p :: ps => !(ps.contains p) && different ps

def collinear (blocks : List Nat) (r s t : Nat) : Bool :=
  let triple := (1 <<< r) ||| (1 <<< s) ||| (1 <<< t)
  blocks.any fun line => (line &&& triple) == triple

/-- Two distinct baselines and the six crossing incidences of a Pappus frame. -/
def configuration (C : Nat → Nat → Nat → Bool) (p : Frame) : Bool :=
  different [p.a,p.b,p.c,p.x,p.y,p.z,p.u,p.v,p.w] &&
  C p.a p.b p.c && C p.x p.y p.z && !(C p.a p.b p.x) &&
  C p.a p.y p.u && C p.b p.x p.u &&
  C p.a p.z p.v && C p.c p.x p.v &&
  C p.b p.z p.w && C p.c p.y p.w

def obeysPappus (C : Nat → Nat → Nat → Bool) : Prop :=
  ∀ p : Frame, configuration C p = true → C p.u p.v p.w = true

theorem violates_of_witness (C : Nat → Nat → Nat → Bool) (p : Frame)
    (h : configuration C p = true) (hn : C p.u p.v p.w = false) : ¬ obeysPappus C :=
  fun all => Bool.noConfusion (hn.symm.trans (all p h))

structure DesarguesFrame extends Frame where
  o : Nat

/-- Perspective triangles with noncollinear triples of vertices, three
distinct rays at o, and the intersections of corresponding sides. -/
def perspective (C : Nat → Nat → Nat → Bool) (p : DesarguesFrame) : Bool :=
  different [p.o,p.a,p.b,p.c,p.x,p.y,p.z,p.u,p.v,p.w] &&
  !(C p.a p.b p.c) && !(C p.x p.y p.z) &&
  !(C p.o p.a p.b) && !(C p.o p.a p.c) && !(C p.o p.b p.c) &&
  C p.o p.a p.x && C p.o p.b p.y && C p.o p.c p.z &&
  C p.a p.b p.u && C p.x p.y p.u &&
  C p.a p.c p.v && C p.x p.z p.v &&
  C p.b p.c p.w && C p.y p.z p.w

def obeysDesargues (C : Nat → Nat → Nat → Bool) : Prop :=
  ∀ p : DesarguesFrame, perspective C p = true → C p.u p.v p.w = true

theorem violates_of_perspective (C : Nat → Nat → Nat → Bool) (p : DesarguesFrame)
    (h : perspective C p = true) (hn : C p.u p.v p.w = false) : ¬ obeysDesargues C :=
  fun all => Bool.noConfusion (hn.symm.trans (all p h))

def blocks01 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [1179780, 37892, 8658948, 18939908, 38273028, 16777768, 262472, 589960, 140296, 10487816] ++
  [4214792, 34635784, 8912944, 163920, 4196496, 74000, 2101776, 17826832, 33832976, 33621024] ++
  [1314848, 4235296, 2244640, 12584000, 1116224, 17305664, 35659840, 33558912, 8422016, 2360448] ++
  [16801920, 9453824, 2654464, 21102848, 33688064, 1581568, 4522496, 543744, 17074176, 8589312]

theorem design01 : ¬ obeysPappus (collinear blocks01) :=
  violates_of_witness _ ⟨2, 3, 4, 6, 5, 7, 8, 17, 19⟩ rfl rfl

theorem desargues01 : ¬ obeysDesargues (collinear blocks01) :=
  violates_of_perspective _ ⟨⟨3, 7, 12, 4, 5, 11, 19, 22, 8⟩, 1⟩ rfl rfl

def blocks02 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 147524] ++
  [1081476, 2101764, 8651780, 16850948, 38273028, 20971560, 33554760, 264328, 9437704, 70664] ++
  [548872, 2261000, 8912944, 2099280, 65936, 4227600, 33686544, 16797712, 1318928, 279072] ++
  [2106400, 33591328, 1245216, 590400, 17826880, 4460608, 8429632, 33563264, 4211840, 8523904] ++
  [19398784, 1577216, 4333824, 10502400, 17072384, 16910848, 560128, 34621440, 12650496, 35979264]

theorem design02 : ¬ obeysPappus (collinear blocks02) :=
  violates_of_witness _ ⟨1, 2, 3, 5, 10, 21, 8, 22, 12⟩ rfl rfl

theorem desargues02 : ¬ obeysDesargues (collinear blocks02) :=
  violates_of_perspective _ ⟨⟨2, 5, 9, 3, 7, 10, 11, 12, 14⟩, 1⟩ rfl rfl

def blocks03 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [1179780, 2130948, 12587012, 17047556, 34144260, 2097704, 16777544, 69768, 8651784, 33687560] ++
  [1073160, 4751368, 73776, 8421456, 524688, 34603536, 4197392, 282640, 19005456, 136224] ++
  [20987936, 33849376, 9961504, 533568, 1312832, 35655744, 4390976, 4457088, 33571968, 16812160] ++
  [10494080, 1085696, 37757184, 8536320, 2425088, 8456704, 17306112, 172544, 17892352, 2639872]

theorem design03 : ¬ obeysPappus (collinear blocks03) :=
  violates_of_witness _ ⟨1, 2, 3, 11, 6, 18, 5, 17, 24⟩ rfl rfl

theorem desargues03 : ¬ obeysDesargues (collinear blocks03) :=
  violates_of_perspective _ ⟨⟨2, 6, 19, 3, 5, 17, 9, 25, 10⟩, 1⟩ rfl rfl

def blocks04 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [135300, 9438212, 303108, 18939908, 38273028, 2129960, 16777544, 33555592, 139784, 4261896] ++
  [1314824, 8929288, 8396848, 4456528, 524688, 2099728, 197648, 16797712, 34635792, 33817120] ++
  [4211744, 593952, 17956896, 37952, 1574976, 33628224, 10616896, 1114752, 8423552, 20979840] ++
  [2375808, 35655936, 1073408, 4358400, 8716544, 12587520, 17334784, 17042432, 2630656, 33703936]

theorem design04 : ¬ obeysPappus (collinear blocks04) :=
  violates_of_witness _ ⟨1, 2, 3, 9, 5, 18, 6, 17, 15⟩ rfl rfl

theorem desargues04 : ¬ obeysDesargues (collinear blocks04) :=
  violates_of_perspective _ ⟨⟨2, 5, 12, 3, 6, 13, 8, 17, 16⟩, 1⟩ rfl rfl

def blocks05 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [135300, 1057796, 10518532, 17104900, 38273028, 33320, 4194632, 17825928, 265224, 2625544] ++
  [33579016, 8585224, 589872, 1310800, 8389008, 139792, 18875408, 33589264, 4214800, 8393760] ++
  [20979744, 2375712, 34734112, 33621056, 2230336, 16814144, 8921152, 35652224, 541824, 4262016] ++
  [303232, 33820928, 2171136, 16924928, 1605888, 17304064, 1118720, 12845568, 4359168, 9455616]

theorem design05 : ¬ obeysPappus (collinear blocks05) :=
  violates_of_witness _ ⟨1, 3, 4, 16, 24, 18, 23, 19, 10⟩ rfl rfl

theorem desargues05 : ¬ obeysDesargues (collinear blocks05) :=
  violates_of_perspective _ ⟨⟨3, 7, 13, 4, 6, 12, 20, 14, 15⟩, 1⟩ rfl rfl

def blocks06 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [1179780, 8393732, 18882564, 4489220, 34144260, 35651624, 33096, 263304, 135688, 17827848] ++
  [4268040, 8929288, 12582960, 526416, 8592, 1114640, 2114576, 33820688, 16941072, 17302048] ++
  [197664, 1085472, 286752, 20972608, 2166848, 33693760, 9699392, 37749376, 8456320, 16797824] ++
  [2654336, 4722944, 34619648, 17105152, 10617088, 2361856, 8430080, 33590272, 1582080, 4343808]

theorem design06 : ¬ obeysPappus (collinear blocks06) :=
  violates_of_witness _ ⟨1, 3, 4, 12, 10, 23, 9, 25, 14⟩ rfl rfl

theorem desargues06 : ¬ obeysDesargues (collinear blocks06) :=
  violates_of_perspective _ ⟨⟨2, 5, 9, 4, 6, 10, 11, 14, 24⟩, 1⟩ rfl rfl

def blocks07 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [1179780, 8422404, 2166788, 17047556, 38273028, 2228264, 4194632, 33555592, 328200, 8407048] ++
  [17305608, 1089544, 8392752, 294992, 16777616, 35652112, 140304, 4261904, 1589264, 533024] ++
  [1115168, 33832992, 21004320, 527424, 34607168, 10494016, 16973888, 37504, 2361472, 4219008] ++
  [8978560, 151808, 33628416, 2654464, 9699584, 17828352, 12714496, 4461568, 18891776, 33720320]

theorem design07 : ¬ obeysPappus (collinear blocks07) :=
  violates_of_witness _ ⟨1, 2, 4, 13, 19, 9, 18, 10, 14⟩ rfl rfl

theorem desargues07 : ¬ obeysDesargues (collinear blocks07) :=
  violates_of_perspective _ ⟨⟨2, 5, 23, 3, 6, 25, 8, 10, 12⟩, 1⟩ rfl rfl

def blocks08 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [163972, 9438212, 17043460, 2629636, 37814276, 4198440, 33554760, 524936, 328712, 16812040] ++
  [1073160, 10616840, 16785456, 8650832, 2097552, 68112, 136208, 4734992, 34635792, 1311264] ++
  [2130976, 33701920, 8978464, 4203584, 1181760, 561216, 18939968, 16794752, 12585088, 1118336] ++
  [33824896, 8409344, 205056, 4489472, 18350336, 35656192, 8430080, 21103104, 34081792, 2377728]

theorem design08 : ¬ obeysPappus (collinear blocks08) :=
  violates_of_witness _ ⟨1, 2, 4, 7, 19, 9, 17, 8, 14⟩ rfl rfl

theorem desargues08 : ¬ obeysDesargues (collinear blocks08) :=
  violates_of_perspective _ ⟨⟨3, 6, 14, 4, 7, 15, 8, 20, 2⟩, 1⟩ rfl rfl

def blocks09 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [163972, 267268, 9445380, 18939908, 38273028, 33554984, 1048904, 20971656, 2100232, 561160] ++
  [204808, 8667144, 540720, 16781392, 8592, 2359824, 4260880, 8521744, 34635792, 16909344] ++
  [12587040, 2138144, 1376288, 8422464, 591936, 4464704, 35782720, 8454784, 1574016, 33818752] ++
  [2117760, 33624320, 4342016, 17072384, 11010304, 4229632, 1184256, 17310208, 33580032, 17844224]

theorem design09 : ¬ obeysPappus (collinear blocks09) :=
  violates_of_witness _ ⟨1, 2, 3, 14, 5, 19, 6, 18, 25⟩ rfl rfl

theorem desargues09 : ¬ obeysDesargues (collinear blocks09) :=
  violates_of_perspective _ ⟨⟨3, 6, 13, 4, 7, 11, 8, 17, 18⟩, 1⟩ rfl rfl

def blocks10 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [135300, 1057796, 10518532, 17104900, 38273028, 524840, 33554760, 1081480, 4326408, 2361352] ++
  [8458248, 16801800, 1310768, 2162768, 16777616, 12583440, 35856, 544784, 33693712, 8406048] ++
  [35655712, 4268064, 16941088, 267328, 20973632, 565312, 9568320, 2105984, 33621120, 8915072] ++
  [4472960, 4231424, 8659200, 2244864, 1638656, 199168, 17830400, 33849856, 19399680, 34621440]

theorem design10 : ¬ obeysPappus (collinear blocks10) :=
  violates_of_witness _ ⟨2, 3, 4, 22, 20, 21, 10, 23, 18⟩ rfl rfl

theorem desargues10 : ¬ obeysDesargues (collinear blocks10) :=
  violates_of_perspective _ ⟨⟨3, 7, 13, 4, 5, 12, 20, 14, 21⟩, 1⟩ rfl rfl

def blocks11 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [135300, 1311748, 10493956, 17334276, 37814276, 2097704, 16777544, 4456584, 34079752, 149512] ++
  [8425480, 1122312, 33587248, 1572944, 65936, 4203024, 8391696, 282640, 19005456, 197664] ++
  [4722720, 17047584, 9453600, 2102336, 4229184, 33693760, 8716352, 8913536, 42112, 17827968] ++
  [35668096, 34607360, 549120, 2392320, 12714240, 33819136, 16847360, 1212928, 20988928, 2689024]

theorem design11 : ¬ obeysPappus (collinear blocks11) :=
  violates_of_witness _ ⟨1, 2, 4, 12, 5, 19, 7, 18, 15⟩ rfl rfl

theorem desargues11 : ¬ obeysDesargues (collinear blocks11) :=
  violates_of_perspective _ ⟨⟨2, 5, 13, 4, 7, 11, 8, 23, 24⟩, 1⟩ rfl rfl

def blocks12 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [1179780, 8393732, 16818180, 2424836, 38273028, 557096, 33554760, 2097800, 68616, 17043464] ++
  [4333576, 9453576, 278576, 8912976, 8592, 16843280, 2229264, 4229136, 34607120, 4198944] ++
  [17826848, 10493984, 33751072, 4457536, 16910400, 2134080, 1122368, 33588352, 8652928, 594048] ++
  [20988032, 151808, 1343744, 12648704, 19398912, 1575424, 33825280, 8552960, 549888, 35670016]

theorem design12 : ¬ obeysPappus (collinear blocks12) :=
  violates_of_witness _ ⟨2, 3, 4, 7, 6, 5, 9, 8, 19⟩ rfl rfl

theorem desargues12 : ¬ obeysDesargues (collinear blocks12) :=
  violates_of_perspective _ ⟨⟨2, 6, 8, 3, 7, 10, 9, 11, 25⟩, 1⟩ rfl rfl

def blocks13 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [1179780, 8422404, 18878468, 4464644, 34144260, 294952, 4194632, 4744, 68616, 8527880] ++
  [35667976, 18350088, 10485808, 196688, 33554832, 533008, 1311760, 16795664, 4231184, 16908832] ++
  [33563680, 1118240, 4735008, 2622528, 9439296, 33820736, 16818240, 20972672, 559232, 2171008] ++
  [8667264, 8917248, 1073408, 2261248, 17105152, 2361856, 34636288, 12648960, 152576, 37881856]

theorem design13 : ¬ obeysPappus (collinear blocks13) :=
  violates_of_witness _ ⟨2, 3, 4, 17, 18, 19, 13, 16, 20⟩ rfl rfl

theorem desargues13 : ¬ obeysDesargues (collinear blocks13) :=
  violates_of_perspective _ ⟨⟨2, 6, 8, 3, 7, 10, 9, 11, 22⟩, 1⟩ rfl rfl

def blocks14 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [163972, 1311748, 8458244, 18882564, 38273028, 2162728, 8388936, 262792, 33557512, 1183752] ++
  [4218888, 17334280, 34603056, 4227152, 2097552, 16781840, 590864, 149520, 8658960, 533024] ++
  [37920, 17055776, 12714016, 140352, 17827904, 2625600, 33882176, 20972672, 8915072, 33575040] ++
  [1122432, 4460800, 33595648, 1589504, 16974080, 4262400, 9470464, 35783168, 10503168, 2394112]

theorem design14 : ¬ obeysPappus (collinear blocks14) :=
  violates_of_witness _ ⟨1, 2, 3, 5, 12, 15, 11, 16, 17⟩ rfl rfl

theorem desargues14 : ¬ obeysDesargues (collinear blocks14) :=
  violates_of_perspective _ ⟨⟨3, 5, 13, 4, 7, 11, 21, 14, 19⟩, 1⟩ rfl rfl

def blocks15 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [135300, 1082372, 10493956, 17104900, 38273028, 16810024, 262472, 2097800, 21512, 1574920] ++
  [33628168, 12713992, 1114160, 4196432, 33554832, 16785936, 8651792, 561168, 2244624, 8913440] ++
  [33686560, 2363424, 4218912, 533568, 8458304, 35684416, 17956928, 4260992, 8423552, 1319040] ++
  [17318016, 20975872, 172288, 9453824, 2687232, 199168, 34607616, 4489728, 18877440, 33835008]

theorem design15 : ¬ obeysPappus (collinear blocks15) :=
  violates_of_witness _ ⟨1, 2, 4, 19, 20, 11, 22, 12, 5⟩ rfl rfl

theorem desargues15 : ¬ obeysDesargues (collinear blocks15) :=
  violates_of_perspective _ ⟨⟨2, 5, 9, 3, 6, 10, 8, 14, 19⟩, 1⟩ rfl rfl

def blocks16 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [1179780, 8422404, 18878468, 4464644, 34144260, 528424, 33554760, 4194952, 2229256, 1116168] ++
  [8413192, 17072136, 16785456, 2162768, 262544, 8391184, 1053712, 4734992, 33718288, 2130464] ++
  [328736, 34619424, 12714016, 533568, 16910400, 4231232, 9699392, 16794752, 559232, 8458368] ++
  [35659904, 151808, 1089792, 21037312, 11010304, 33821184, 205312, 18350592, 37751808, 2377728]

theorem design16 : ¬ obeysPappus (collinear blocks16) :=
  violates_of_witness _ ⟨1, 3, 4, 6, 9, 14, 8, 16, 23⟩ rfl rfl

theorem desargues16 : ¬ obeysDesargues (collinear blocks16) :=
  violates_of_perspective _ ⟨⟨2, 5, 15, 3, 6, 14, 8, 23, 9⟩, 1⟩ rfl rfl

def blocks17 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [135300, 1311748, 10493956, 17334276, 37814276, 524840, 2097480, 34603144, 35848, 8458248] ++
  [16916488, 4472840, 8650800, 4202576, 65936, 17826320, 21520, 34080784, 2261008, 33563680] ++
  [4231200, 18890784, 1245216, 8520768, 16844864, 1577024, 33849408, 8422016, 20972672, 2361472] ++
  [548992, 17043712, 1089792, 33702144, 13107456, 4327936, 35656192, 336384, 2688000, 9455616]

theorem design17 : ¬ obeysPappus (collinear blocks17) :=
  violates_of_witness _ ⟨1, 2, 3, 20, 9, 24, 10, 25, 19⟩ rfl rfl

theorem desargues17 : ¬ obeysDesargues (collinear blocks17) :=
  violates_of_perspective _ ⟨⟨2, 5, 12, 3, 6, 13, 8, 17, 22⟩, 1⟩ rfl rfl

def blocks18 : List Nat :=
  [30, 226, 1794, 14338, 114690, 917506, 7340034, 58720258, 2340, 16964] ++
  [163972, 1053700, 8462340, 19136516, 38273028, 16777768, 4194632, 33562760, 265224, 561160] ++
  [10502152, 1245192, 540720, 8392784, 1048976, 270864, 33621008, 2230288, 21004304, 8520736] ++
  [35655712, 1089568, 4522016, 2131008, 591936, 16916544, 34865216, 2163328, 17302656, 12585088] ++
  [282752, 16847104, 2629888, 33702144, 8683776, 33589760, 4329984, 9961984, 4219904, 17844224]

theorem design18 : ¬ obeysPappus (collinear blocks18) :=
  violates_of_witness _ ⟨1, 3, 4, 23, 16, 13, 14, 12, 25⟩ rfl rfl

theorem desargues18 : ¬ obeysDesargues (collinear blocks18) :=
  violates_of_perspective _ ⟨⟨3, 6, 10, 4, 7, 9, 8, 18, 21⟩, 1⟩ rfl rfl

end Pappus25

#print axioms Pappus25.design01
#print axioms Pappus25.design02
#print axioms Pappus25.design03
#print axioms Pappus25.design04
#print axioms Pappus25.design05
#print axioms Pappus25.design06
#print axioms Pappus25.design07
#print axioms Pappus25.design08
#print axioms Pappus25.design09
#print axioms Pappus25.design10
#print axioms Pappus25.design11
#print axioms Pappus25.design12
#print axioms Pappus25.design13
#print axioms Pappus25.design14
#print axioms Pappus25.design15
#print axioms Pappus25.design16
#print axioms Pappus25.design17
#print axioms Pappus25.design18
#print axioms Pappus25.desargues01
#print axioms Pappus25.desargues02
#print axioms Pappus25.desargues03
#print axioms Pappus25.desargues04
#print axioms Pappus25.desargues05
#print axioms Pappus25.desargues06
#print axioms Pappus25.desargues07
#print axioms Pappus25.desargues08
#print axioms Pappus25.desargues09
#print axioms Pappus25.desargues10
#print axioms Pappus25.desargues11
#print axioms Pappus25.desargues12
#print axioms Pappus25.desargues13
#print axioms Pappus25.desargues14
#print axioms Pappus25.desargues15
#print axioms Pappus25.desargues16
#print axioms Pappus25.desargues17
#print axioms Pappus25.desargues18
