import Owner36CofactorOracle

namespace Certificate25Offset0
namespace Owner36PerfectOffset25x0
structure Dictionary where
  count : Nat
  width : Nat
  valueBits : Nat
  buckets : Nat
  bucketMultiplier : Nat
  slotMultiplier : Nat
  displacementWidth : Nat
  displacements : Array Nat
  blocks : Array Nat

def blockValue (a : Array Nat) (width i : Nat) : Nat :=
  let block := a[i/16]?.getD 0
  (block >>> ((i%16)*width)) % 2^width

def record (t : Dictionary) (i : Nat) : Nat := blockValue t.blocks t.width i

def address (t : Dictionary) (key : Nat) : Nat :=
  let bucket := (key*t.bucketMultiplier%2305843009213693951)%t.buckets
  let d := blockValue t.displacements t.displacementWidth bucket
  if d ≥ t.count then d-t.count else
    ((key*t.slotMultiplier%2305843009213693951)%t.count+d)%t.count

def lookup (t : Dictionary) (key : Nat) : Option Nat :=
  let i := address t key
  let row := record t i
  if i<t.count && (row >>> t.valueBits) == key
  then some (row % 2^t.valueBits) else none

theorem lookup_sound {table : Dictionary} {key value : Nat}
    (h : lookup table key = some value) :
    ∃ i < table.count, record table i >>> table.valueBits = key ∧
      record table i % 2^table.valueBits = value := by
  unfold lookup at h
  dsimp only at h
  split at h
  · rename_i guard
    obtain ⟨bounds,tag⟩ := Bool.and_eq_true_iff.mp guard
    exact ⟨_,of_decide_eq_true bounds,beq_iff_eq.mp tag,Option.some.inj h⟩
  · cases h

def cofactorKey (stage length p m rep m' rep' phase : Nat) : Nat :=
  let shape := (stage*512+length)*32+p
  let first := (shape*1024+m)*1024+rep
  let second := (first*1024+m')*1024+rep'
  second*32+phase

def normalKey (p m b : Nat) : Nat := (p*1024+m)*1024+b

def normalDictionary : Dictionary := ⟨68,45,20,34,463756214044909311,1009529486680273761,8,#[
0x746c00625f035e020600000101554400,
0x506058606010e7a0079760001030701,
0x40e
],#[
0x18400980201ac510200108463c89e2600631e430040041c227f002688c791c826011708be400806b844bd0045318f23b88601ac2004401011708b9e008c0b06c130040618f233044022c5104c010a863c8d42600371444400429,
0x1422c4802788c791841a00863c8020080031e46d0340218f225832020c0b0080200063c8040100171e45f01c01588005802078c790780a01063c8780a00971003500c0118f22484601ae110ec0136160480e00804b144160041c,
0x18f21c028012c2001c0500c63c8681180231e46908c0458800180204ae115fc013d5708b720093831e43d0f40018f228086020c7906c0100870892a0296a21e46f0045a58a205002180c791e02801063c8de0f80431e44310c00,
0x18f21b004012c10004010016288220084eb144140041758400d802018c7914401005602002008002144490041858801680a010c790a40200460580200800b845c00050718f23403201dc790f00501443c8ae0080a31e41104400,
0x18f214050000c791943d0057089a80084e30801100404
]⟩
theorem normal_landmarks : lookup normalDictionary 2180169 = some 1048 ∧ lookup normalDictionary 3269743 = some 31746 ∧ lookup normalDictionary 24241247 = some 7169 := by decide +kernel
def maskDictionary : Dictionary := ⟨57,69,6,29,463756214044909311,1009529486680273761,7,#[
0x16e7460114b0100fc5000401c81,
0x6fd830581cc570000814001
],#[
0x4605c4000c0000017a302e20006288020c106031e4220000002e83018f20f800000164180c790400000008a0c06058040000002d06031e443000000388c0b8f203800000324182c400140000011a1816200020000009918171e4050000006286058a200c22008283300c20004000000020c070880200000079040b010018440108a83018f2260000001d,
0x4180c79098000000ca08162000228802120cc03844010000000283018f206800000104102c51006110042320c160800308802185060302c0100000014820588000c22008094600879006110047620c161000228802189020b080050000000486058a200c22008694180c790f4000000da3004288023c8020a90c0b080010000004c830581200c2200860,
0x4302c200061100433a0c063c80400000039060b144018440104a83018f20c800000144180e11014000000fa0c162000b088020911802844010000005c820583600c22008464082c51006110040220c161000200000031040b100010000000e83018f20a0000001346008510047900435a0c063c850000000690603080010000001883018f2050000000f,
0x860588000c22008674182c200061100430a0c063c8340000005506031e41100000024810584002c22008034180c790040000006a0c16080020000003118021e4018440135a83018f21180000018
]⟩
theorem mask_landmarks : lookup maskDictionary 1837575300628611072 = some 0 ∧ lookup maskDictionary 2359995917433569280 = some 27 ∧ lookup maskDictionary 2522829189648744448 = some 50 := by decide +kernel
def maskPool : Array Nat := #[
0xff00ff00ff00ff00ff00ff0,
0x699669699669966996966996,
0x3cc3,
0x4218,
0xcccc,
0xcc33cc33,
0xa5a5a5a5,
0xf00f0ff0,
0x6609009,
0x3c0300c,
0x696969969696,
0x969696696969,
0xff00ff00ff0,
0xfffffffffff6,
0xfff6fffbffff,
0xfffff6fffbff,
0xdfffffffffff,
0xfffffbdfffff,
0xfffffffffffd,
0xfbffffffffbf,
0xff6fffbfffff,
0xfffffdfff6ff,
0xfdffffffffdf,
0xfffdfff6ffff,
0xf6ffffffff6f,
0xfffbffffffff,
0xffbffffdffff,
0xffdfff6fffff,
0xffffffffdfff,
0xffffbffffdff,
0x966996966996,
0x699669699669,
0xa5a5a5a5a5a5,
0x300c3003c003,
0x600660099009,
0xf00ff00ff00f,
0xc300cc003c0,
0x5a5a5a5a5a5a,
0xaa5555aaaa5555aaaa5555aa,
0x50aa050050a0a0550a00a05,
0x996699669966996699669966,
0x669966996699669966996699,
0xf0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0,
0xf0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f,
0xfb0f00f70070ff00ff0b00b0e70f00ff00f0fb00ff07007,
0xbe0f00fd00d0ff00ff0e00e07d0f00ff00f0be00ff0d00d,
0xf00f0ff00ff0f00ff00f0ff0f00f0ff00ff0f00ff00f0ff0,
0x7d7d7d7ddbdbdbdbbebebebee7e7e7e77d7d7d7ddbdbdbdb,
0x8282000420200441000041081010088200008220040420,
0xffbefffbffffffffdfff7dffffffdfff7dffe7ffbedffb7d,
0xfffbffffffffdfff7dffe7ffdfff7dffe7ffbedffb7dffe7
]
end Owner36PerfectOffset25x0

namespace Owner36FullChecks
open Owner36PerfectOffset25x0 Owner36Mask
def getRank : Nat → Nat → Nat × Nat
  | 2, m => match m with
    | 81 => (54,0x1b039ffc0e832ffe0ac0f7ff0660a3ff823059ffc0f806ffe0541a7ff05209bff813049ffc1680affe0bc107ff00e033ff80f02dffc1a81affe0c4157ff04e08bff805029ffc12812ffe024177ff01603bff819061ffc10804ffe044047ff01a063ff803021ffc0b802ffe004007ff)
    | 121 => (110,0x370700841c8130440f81d00b029ffc1182e07e1ac1d8680180700a828ffe03c1205d05e18c200480d807c1e7ff0d20680686103a0600b04e052143ff8550200ac128450bc148180330c9ffc2080609215c368360400481e80affe0b43506703609c0705c0c411c0f7ff0321800b84d09e150150440a20cbff8050ac0d4088090581981305b08dffc2f84c0a610c188040680203285affe12c2100300e164250020b0004007ff)
    | 529 => (253,0x7ffffffffff869ffe223fffff0d415ffffff11203bff809ffe0603582d0b1fffffffffffffc457ff01ffffff8f9015fffff8cb033ffc367ff05c0d02c8b0fffffffffffffe2afff893fffffc458bafffffc08024ffe33fff8441f421405ffffffffffffff199ffc0d7ffffe07436fffffe14817fff06bffc2d0c316218ffffffffffffff8edffe27bfffff158083fffff1280ebff898ffe1c0460dd177fffffffffffffc08fff04bfffff83e1a1fffff8d608bffc7dfff10c15406016fffffffffffffe0cbff8a9fffffc66883fffffc0d850ffe187ff89c03c0e0377fffffffffffff0a7ffc187ffffe17c1b7ffffe1742dfff189ffc590e40c831bfffffffffffff874ffe2d3fffff1dc39bfffff13e19bff82affe32056890043fffffffffffffc4afff077fffff880133fffff8e10e3ffc46fff1bc1d85e079fffffffffffffe2dbff8bffffffc0904cfffffc1307cffe3c3ff8f407e3a068ffffffffffffff1afffc237ffffe2847e7ffffe1a043fff0adffc0680802e0b3fffffffffffff8f8ffe32bfffff0662bffffff15424bff8b9ffe08c67043109fffffffffffffc0e7ff0a3fffff8c20c5fffff8ec13bffc0ffff07225c378dcfffffffffffffe0f7ff8d5fffffc2a015fffffc188a8ffe20bff84f0c026c1bffffffffffffff0bdffc2e7ffffe38c62fffffe1cc59fff1cbffc3282918e23ffffffffffffff87fffe383fffff0ea1e3fffff16a2fbff84bffe1ec778f31cffffffffffffffc507ff0cffffff807057fffff8f7193ffc577ff1222e011042fffffffffffffe307ff8ebfffffc4b0dbfffffc1e0d4ffe053ff8a71021384d7fffffffffffff1c5ffc397ffffe0a0477ffffe1f86ffff0efffc5e84a0f43cbfffffffffffff806ffe3dbfffff16e107fffff1803abff8daffe34c098a609bfffffffffffffc13fff0fbfffff8491e3fffff8051ebffc207ff1d2364690a5fffffffffffffe123ff804fffffc6c0a4fffffc23803ffe28fff802144004007ff)
    | _ => (0,0)
  | 3, m => match m with
    | 11 => (5,0x1ffc017fffffffc01804003ffc007ff)
    | 32 => (8,0xfffffffffff007ffc037fffffffffffff00bffc027fffffffffffff00fffc017fffffffffffff003ffc007ff)
    | 121 => (5,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc027fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff007ffffffffffffffffffffffffffffffffffffffffffffffc017fffffffffffff003ffc007ff)
    | 529 => (253,0x7ffffffffff8aeffe2dbfffff07832bfffff0882bfff8efffe0bc638b70b1fffffffffffffc67fff07bfffff8cb0fbfffff886175ffc2afff08a240718b0fffffffffffffe3c3ff8c1fffffc2e830fffffc640c5ffe2e3ff85b0b204805ffffffffffffff029ffc247ffffe3b0707ffffe034687ff03dffc3882207c18ffffffffffffff835ffe333fffff0fc24ffffff09e36fff881ffe21c7406a177fffffffffffffc2b7ff0a7fffff81008dfffff8911cdffc727ff13a2c44b016fffffffffffffe1dfff8d7fffffc4f8f6fffffc698f1ffe12bff8b30f4308377fffffffffffff131ffc2f7ffffe0c454fffffe0607e7ff15bffc648431dc31bfffffffffffff8b9ffe38bfffff180173fffff0b402bff813ffe37c0601d043fffffffffffffc6d7ff0d3fffff85201ffffff89c02bffc3b7ff1ea34824879fffffffffffffe3efff8edfffffc708bffffffc6f020ffe367ff80e1361d468ffffffffffffff03fffc3a7ffffe1cc397ffffe08c15fff07fffc120641420b3fffffffffffff840ffe3e3fffff00a097fffff0ca0dbff8a2ffe0e8168cd109fffffffffffffc30fff0fffffff8941abfffff8a7083ffc047ff0a03cc7c8dcfffffffffffffe20bff806fffffc13088fffffc7484cffe1afff8661780a01bffffffffffffff147ffc457ffffe2d41dfffffe0b82bfff19dffc3e0850a823ffffffffffffff8c4ffe047fffff08e3affffff0e018bff834ffe248270801cffffffffffffffc72fff12bfffff8d613dfffff8b20dbffc4bfff15005c56042fffffffffffffe027ff81cfffffc34051fffffc7a078ffe3ebff8be1ba3604d7fffffffffffff055ffc507ffffe3dc027ffffe0e441fff0c1ffc6a0a600e3cbfffffffffffff84bffe09ffffff1122d3fffff0f623bff8c3ffe3a83783309bfffffffffffffc367ff157fffff81b0cffffff8bd133ffc14fff0060e02f8a5fffffffffffffe237ff832fffffc5501afffffc010a4ffe233ff81900222c007ff)
    | _ => (0,0)
  | 11, m => match m with
    | 4 => (2,0x3ffc007ff)
    | 9 => (6,0x3009ffc02802ffe004007ff)
    | 16 => (4,0xfffffffffff003ffc017fffffffffffff007ffc007ff)
    | 27 => (18,0x24087ff00a023ff80d019ffc0780affe02c017ff00201bff803009ffc0880effe01c007ff)
    | 32 => (8,0xfffffffffff00bffc017fffffffffffff007ffc027fffffffffffff003ffc037fffffffffffff00fffc007ff)
    | 64 => (16,0xfffffffffff01bffc017fffffffffffff007ffc027fffffffffffff013ffc037fffffffffffff01fffc047fffffffffffff00bffc057fffffffffffff017ffc067fffffffffffff003ffc077fffffffffffff00fffc007ff)
    | 81 => (54,0x1b069ffc0b808ffe0c4187ff042073ff80b029ffc0982affe09c027ff06a083ff82b049ffc16822ffe0a4167ff01a07bff833015ffc0e802ffe0940c7ff0060a3ff81101dffc03812ffe024087ff00a06bff81f019ffc0782effe0bc137ff00201bff81502dffc11832ffe064007ff)
    | 529 => (506,0xfd23a5e49e9443324c0ae9f52c83f8dc8512a0700be920036418c21ac23dffcec98b0e21dcb81153c07dcce97a2805dc1d9a824c334d21e93982489f042ffe2ecfc9633566704889612e514c818226a0940308c03a0b8de898334340b07ff32e1b42d8e5390034a31311da698e20f301e178f6167164644af0a80c4213ff8791b65340f9f43067d8e5895378030589f316c5485b9362ca0a8d81ee345ffcaa94908a54c130ff1581ac1e9d209c1bcee90e17001cdd1391e02f8c00c6ffe0dcdb93711a1483d95c20a77cf409005a71cb301e2a2110869b638c448f27ff2260ac179c10fc7c40919f30e010691e53626f8bf0a1190384410d4148423ff9ef1324847d8aa2da3081f92f034450d199b038390f594c16a520ee036059ffc689070320d46b0e92e43646b8302ac584c28740944ece80890283a8e114affe6b4ba90b2d2408328282e61fc2319823e5bc661aa1161682e8da3e4550377ff11e78c018a325c76c6c01304e170ed0dd2b2490881d51bc0c4d01001cc633ff96b0ae3d4eb95a2ae620569c90e40884d9432f81d89296200a1b007078161ffc268c53ce444c30d307c51cb88880c8164969d43ac1d4f31d3264458051ceffe4a4998df0966c8278ee3c24644f0a602e45c1913c37e1c0d39f8048658797ff016684e897f3bc714cf0811822d0741cf2022285110f1e85ec6212c25005bff8e702a3245c8102821508d8691944a8c68eb1c40202f97829e6281d0ba269ffce18833767b41e0bd2086d4088e02d852c6a93a2d06a4011230ac50826058ffe294788b324e1a01c9b40aa6cc7b1ae2122fcc90ce1f22187b91c0a0760bb7ff30257cd28611286bc350ef2b6430f80c71527a81a04921432cf11582d426bff86339a274ca8c0256468c49032440e042893090650c998e13e2b8330fc371ffc9f84131e33c760a73940a4559380f410c3e8a01f438c0c0732e85b8470dcffe084578870124601188018614ca70bc00219c7c060066270238400f8080007ff)
    | _ => (0,0)
  | 23, m => match m with
    | 64 => (8,0xffffffffffffffffffffff00bfffffffffffffc037ffffffffffffffffffffffff00ffffffffffffffc027ffffffffffffffffffffffff003fffffffffffffc017ffffffffffffffffffffffff007fffffffffffffc007ff)
    | 81 => (54,0x1b041ffc12822ffe0d4157ff04e09bff80d009ffc1781effe0cc167ff056073ff829025ffc04832ffe04c1a7ff04601bff815005ffc18816ffe074187ff042023ff81905dffc0b824ffe0b4077ff002043ff811031ffc01814ffe07c147ff016033ff80f035ffc0380affe014007ff)
    | 121 => (11,0x7ffffffffffffffffffffffff00bfffffffffffffffffffffffffff80afffffffffffffffffffffffffffc027ffffffffffffffffffffffffffe027fffffffffffffffffffffffffff007fffffffffffffffffffffffffff808fffffffffffffffffffffffffffc017ffffffffffffffffffffffffffe01ffffffffffffffffffffffffffff003fffffffffffffffffffffffffff806fffffffffffffffffffffffffffc007ff)
    | _ => (0,0)
  | _,_ => (0,0)

def candidates : Nat → Nat → List Nat
  | 3, m => match m with
    | 96 => [1,19,17,323,7,133,119,2261,5,95,85,1615,35,665,595,11305,25,475,425,8075,175,3325,2975,56525,13,247,221,4199,91,1729,1547,29393,65,1235,1105,20995,455,8645,7735,146965,325,6175,5525,104975,2275,43225,38675,734825,11,209,187,3553,77,1463,1309,24871,55,1045,935,17765,385,7315,6545,124355,275,5225,4675,88825,1925,36575,32725,621775,143,2717,2431,46189,1001,19019,17017,323323,715,13585,12155,230945,5005,95095,85085,1616615,3575,67925,60775,1154725,25025,475475,425425,8083075]
    | _ => []
  | 4, m => match m with
    | 16 => [1,17,7,119,5,85,35,595,13,221,91,1547,65,1105,455,7735]
    | 32 => [1,19,17,323,7,133,119,2261,5,95,85,1615,35,665,595,11305,13,247,221,4199,91,1729,1547,29393,65,1235,1105,20995,455,8645,7735,146965]
    | 48 => [1,19,17,323,7,133,119,2261,5,95,85,1615,35,665,595,11305,25,475,425,8075,175,3325,2975,56525,13,247,221,4199,91,1729,1547,29393,65,1235,1105,20995,455,8645,7735,146965,325,6175,5525,104975,2275,43225,38675,734825]
    | 96 => [1,29,19,551,17,493,323,9367,7,203,133,3857,119,3451,2261,65569,5,145,95,2755,85,2465,1615,46835,35,1015,665,19285,595,17255,11305,327845,25,725,475,13775,425,12325,8075,234175,175,5075,3325,96425,2975,86275,56525,1639225,13,377,247,7163,221,6409,4199,121771,91,2639,1729,50141,1547,44863,29393,852397,65,1885,1235,35815,1105,32045,20995,608855,455,13195,8645,250705,7735,224315,146965,4261985,325,9425,6175,179075,5525,160225,104975,3044275,2275,65975,43225,1253525,38675,1121575,734825,21309925]
    | 192 => [1,31,29,899,19,589,551,17081,17,527,493,15283,323,10013,9367,290377,7,217,203,6293,133,4123,3857,119567,119,3689,3451,106981,2261,70091,65569,2032639,5,155,145,4495,95,2945,2755,85405,85,2635,2465,76415,1615,50065,46835,1451885,35,1085,1015,31465,665,20615,19285,597835,595,18445,17255,534905,11305,350455,327845,10163195,25,775,725,22475,475,14725,13775,427025,425,13175,12325,382075,8075,250325,234175,7259425,175,5425,5075,157325,3325,103075,96425,2989175,2975,92225,86275,2674525,56525,1752275,1639225,50815975,13,403,377,11687,247,7657,7163,222053,221,6851,6409,198679,4199,130169,121771,3774901,91,2821,2639,81809,1729,53599,50141,1554371,1547,47957,44863,1390753,29393,911183,852397,26424307,65,2015,1885,58435,1235,38285,35815,1110265,1105,34255,32045,993395,20995,650845,608855,18874505,455,14105,13195,409045,8645,267995,250705,7771855,7735,239785,224315,6953765,146965,4555915,4261985,132121535,325,10075,9425,292175,6175,191425,179075,5551325,5525,171275,160225,4966975,104975,3254225,3044275,94372525,2275,70525,65975,2045225,43225,1339975,1253525,38859275,38675,1198925,1121575,34768825,734825,22779575,21309925,660607675]
    | _ => []
  | _,_ => []

def actualMask (key : Nat) : Nat :=
  let delta := key % 32
  let r' := (key >>> 5) % 1024
  let m' := (key >>> 15) % 1024
  let r := (key >>> 25) % 1024
  let m := (key >>> 35) % 1024
  let p := (key >>> 45) % 32
  let size := (key >>> 50) % 512
  let stage := key >>> 59
  let (t,word) := getRank p m
  let (t',word') := getRank p m'
  let us := candidates stage size
  if us.length != size then 0 else
  if m' = 0 then
    rowBits (fun u => (rankClass t word ((r*u)%m)).isNone) us
  else
    let g := t.gcd t'
    rowBits (fun u =>
      match rankClass t word ((r*u)%m), rankClass t' word' ((r'*u)%m') with
      | some x, some y => (x+delta)%g != y%g
      | _, _ => false) us

def rowGood (i : Nat) : Bool :=
  let v := record maskDictionary i
  let key := v >>> maskDictionary.valueBits
  let data := v % 2^maskDictionary.valueBits
  maskPool[data]? == some (actualMask key)

def batch (lo n : Nat) : Bool := (List.range' lo n).all rowGood

def multiplier : Nat → Nat → Nat
  | 2, m => match m with
    | 81 => 41
    | 121 => 61
    | 529 => 265
    | _ => 0
  | 3, m => match m with
    | 11 => 4
    | 32 => 11
    | 121 => 81
    | 529 => 353
    | _ => 0
  | 11, m => match m with
    | 4 => 3
    | 9 => 5
    | 16 => 3
    | 27 => 5
    | 32 => 3
    | 64 => 35
    | 81 => 59
    | 529 => 481
    | _ => 0
  | 23, m => match m with
    | 64 => 39
    | 81 => 74
    | 121 => 100
    | _ => 0
  | _,_ => 0

def certifiedRankFields : List (Nat × Nat) := [(2, 81),(2, 121),(2, 529),(3, 11),(3, 32),(3, 121),(3, 529),(11, 4),(11, 9),(11, 16),(11, 27),(11, 32),(11, 64),(11, 81),(11, 529),(23, 64),(23, 81),(23, 121)]
structure MaskQuery where
  stage : Nat
  size : Nat
  p : Nat
  m : Nat
  r : Nat
  m' : Nat
  r' : Nat
  phase : Nat
deriving DecidableEq

def decodeMask (key : Nat) : MaskQuery :=
  ⟨key >>> 59, (key >>> 50)%512, (key >>> 45)%32, (key >>> 35)%1024,
   (key >>> 25)%1024, (key >>> 15)%1024, (key >>> 5)%1024, key%32⟩

def MaskQuery.encode (q : MaskQuery) : Nat :=
  cofactorKey q.stage q.size q.p q.m q.r q.m' q.r' q.phase

def decodeNormal (key : Nat) : Nat × Nat × Nat :=
  (key/1048576,(key/1024)%1024,key%1024)

def normalLawGood (i : Nat) : Bool :=
  let row := record normalDictionary i
  let (p,m,b) := decodeNormal (row >>> normalDictionary.valueBits)
  let v := row % (2^normalDictionary.valueBits)
  b == ((multiplier p m)^(v%1024)*(v/1024))%m

def checkedNormal (p m b : Nat) : Option (Nat × Nat) :=
  let key := normalKey p m b
  if decodeNormal key = (p,m,b) ∧ (p,m) ∈ certifiedRankFields then
    (lookup normalDictionary key).map (fun v => (v/1024,v%1024))
  else none

def checkedFailure (stage n p m r m' r' phase : Nat) : Option Nat :=
  let q : MaskQuery := ⟨stage,n,p,m,r,m',r',phase⟩
  if decodeMask q.encode = q ∧ (candidates stage n).length = n then
    (lookup maskDictionary q.encode).bind fun j => maskPool[j]?
  else none

def packedOracle : Oracle :=
  ⟨candidates,getRank,multiplier,checkedNormal,checkedFailure⟩

theorem actualMask_specs (key : Nat) (q : MaskQuery) (tag : decodeMask key = q)
    (shape : (candidates q.stage q.size).length = q.size) :
    actualMask key = (if q.m' = 0 then rowBits (singleSpec packedOracle q.p q.m q.r)
      (candidates q.stage q.size) else rowBits (pairSpec packedOracle q.p q.m q.r
      q.m' q.r' q.phase) (candidates q.stage q.size)) := by
  subst q
  have length_eq : (candidates (key >>> 59) ((key >>> 50)%512)).length =
      (key >>> 50)%512 := shape
  cases ha : getRank ((key >>> 45)%32) ((key >>> 35)%1024) with
  | mk t word =>
    cases hb : getRank ((key >>> 45)%32) ((key >>> 15)%1024) with
    | mk t' word' =>
      simp only [decodeMask,actualMask,ha,hb,length_eq]
      unfold singleSpec pairSpec packedOracle
      simp [ha,hb]
      by_cases flag : (key >>> 15)%1024=0
      · simp [flag]
      · simp only [flag,if_false]
        apply congrArg (fun f => rowBits f (candidates (key >>> 59) ((key >>> 50)%512)))
        funext u
        cases rankClass t word (((key >>> 25)%1024)*u%((key >>> 35)%1024)) <;>
          cases rankClass t' word' (((key >>> 5)%1024)*u%((key >>> 15)%1024)) <;> rfl

def fieldGood (pm : Nat × Nat) : Bool :=
  let f := getRank pm.1 pm.2
  rowOK (multiplier pm.1 pm.2) pm.2 f.1 f.2

theorem checkedNormal_sound (fields : ∀ pm ∈ certifiedRankFields, fieldGood pm = true)
    (allRows : ∀ i < normalDictionary.count, normalLawGood i = true)
    (p m b r z : Nat) (hit : checkedNormal p m b = some (r,z)) :
    rowOK (multiplier p m) m (getRank p m).1 (getRank p m).2 = true ∧
    b = (multiplier p m)^z*r%m := by
  unfold checkedNormal at hit
  dsimp only at hit
  split at hit
  · rename_i dec
    cases hv : lookup normalDictionary (normalKey p m b) with
    | none => simp [hv] at hit
    | some v =>
      simp [hv] at hit
      obtain ⟨i,lt,tag,data⟩ := lookup_sound hv
      have ok := allRows i lt
      unfold normalLawGood at ok
      dsimp only at ok
      rw [tag,dec.1,data] at ok
      have law := fields (p,m) dec.2
      obtain ⟨hr,hz⟩ := hit
      exact ⟨law, by simpa only [← hr, ← hz] using beq_iff_eq.mp ok⟩
  · cases hit

theorem checkedFailure_sound (allRows : ∀ i < maskDictionary.count, rowGood i = true)
    (q : MaskQuery) (mask : Nat)
    (hit : checkedFailure q.stage q.size q.p q.m q.r q.m' q.r' q.phase = some mask) :
    mask = (if q.m' = 0 then rowBits (singleSpec packedOracle q.p q.m q.r)
      (candidates q.stage q.size) else rowBits (pairSpec packedOracle q.p q.m q.r
      q.m' q.r' q.phase) (candidates q.stage q.size)) := by
  unfold checkedFailure at hit
  dsimp only at hit
  split at hit
  · rename_i valid
    cases hv : lookup maskDictionary q.encode with
    | none => simp [hv] at hit
    | some j =>
      simp [hv] at hit
      obtain ⟨i,lt,tag,data⟩ := lookup_sound hv
      have ok := allRows i lt
      unfold rowGood at ok
      dsimp only at ok
      rw [tag,data] at ok
      have eq := beq_iff_eq.mp ok
      rw [hit] at eq
      exact (Option.some.inj eq).trans (actualMask_specs q.encode q valid.1 valid.2)
  · cases hit

theorem packedAuthentic (fields : ∀ pm ∈ certifiedRankFields, fieldGood pm = true)
    (norms : ∀ i < normalDictionary.count, normalLawGood i = true)
    (masks : ∀ i < maskDictionary.count, rowGood i = true) : Authentic packedOracle where
  normal := checkedNormal_sound fields norms
  single := by
    intro stage n p m r mask hit
    exact checkedFailure_sound masks ⟨stage,n,p,m,r,0,0,0⟩ mask hit
  pair := by
    intro stage n p m r m' r' phase mask pos hit
    have h := checkedFailure_sound masks ⟨stage,n,p,m,r,m',r',phase⟩ mask hit
    change mask = rowBits (pairSpec packedOracle p m r m' r' phase) (candidates stage n)
    simpa only [show ¬m'=0 by omega,if_false] using h
private def Span (f : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

private theorem span_batch (f : Nat → Bool) (lo n : Nat)
    (h : (List.range' lo n).all f = true) : Span f lo (lo+n) := by
  intro i h1 h2
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨h1,h2⟩)

private theorem span_join {f : Nat → Bool} {lo mid hi : Nat}
    (left : Span f lo mid) (right : Span f mid hi) : Span f lo hi := by
  intro i h1 h2
  by_cases a : i<mid
  · exact left i h1 a
  · exact right i (Nat.le_of_not_gt a) h2

private def fieldAt (i : Nat) : Bool :=
  fieldGood (certifiedRankFields[i]?.getD (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_0 : Span fieldAt 0 2 :=
  span_batch fieldAt 0 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_2 : Span fieldAt 2 3 :=
  span_batch fieldAt 2 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_3 : Span fieldAt 3 6 :=
  span_batch fieldAt 3 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_6 : Span fieldAt 6 7 :=
  span_batch fieldAt 6 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_7 : Span fieldAt 7 14 :=
  span_batch fieldAt 7 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_14 : Span fieldAt 14 15 :=
  span_batch fieldAt 14 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_15 : Span fieldAt 15 18 :=
  span_batch fieldAt 15 3 (by decide +kernel)
private theorem fieldAtAll : Span fieldAt 0 18 :=
  (span_join (span_join fieldAt_0 (span_join fieldAt_2 fieldAt_3)) (span_join (span_join fieldAt_6 fieldAt_7) (span_join fieldAt_14 fieldAt_15)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_0 : Span normalLawGood 0 48 :=
  span_batch normalLawGood 0 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_48 : Span normalLawGood 48 68 :=
  span_batch normalLawGood 48 20 (by decide +kernel)
private theorem normalLawGoodAll : Span normalLawGood 0 68 :=
  (span_join normalLawGood_0 normalLawGood_48)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_0 : Span rowGood 0 6 :=
  span_batch rowGood 0 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_6 : Span rowGood 6 12 :=
  span_batch rowGood 6 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_12 : Span rowGood 12 16 :=
  span_batch rowGood 12 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_16 : Span rowGood 16 22 :=
  span_batch rowGood 16 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_22 : Span rowGood 22 29 :=
  span_batch rowGood 22 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_29 : Span rowGood 29 36 :=
  span_batch rowGood 29 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_36 : Span rowGood 36 45 :=
  span_batch rowGood 36 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_45 : Span rowGood 45 51 :=
  span_batch rowGood 45 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_51 : Span rowGood 51 57 :=
  span_batch rowGood 51 6 (by decide +kernel)
private theorem rowGoodAll : Span rowGood 0 57 :=
  (span_join (span_join (span_join rowGood_0 rowGood_6) (span_join rowGood_12 rowGood_16)) (span_join (span_join rowGood_22 rowGood_29) (span_join rowGood_36 (span_join rowGood_45 rowGood_51))))
theorem allAuthentic : Authentic packedOracle := by
  apply packedAuthentic
  · intro pm member
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem member
    have h := fieldAtAll i (Nat.zero_le _) hi
    simpa [fieldAt,hi] using h
  · intro i hi
    exact normalLawGoodAll i (Nat.zero_le _) hi
  · intro i hi
    exact rowGoodAll i (Nat.zero_le _) hi

end Owner36FullChecks

end Certificate25Offset0
