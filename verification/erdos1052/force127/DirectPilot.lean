module
prelude
import Init.Data.List.Basic
import Init.Data.List.Impl
public meta import Init.Data.List.Impl
import Init.Data.List.Nat.Basic
import Init.Data.Nat.Bitwise
import Init.Data.List.Range
import Init.Data.ToString
import Init.Data.Repr
import Init.Omega

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace FleetCertificate


structure State where
  tokens : List Nat
  exponent : Nat
  lower : Nat
  deriving DecidableEq


def huge : Nat := 2 ^ 200

def scale : Nat := 2 ^ 80

def State.budget (s : State) : Nat := s.tokens.foldr (· * ·) 1

def State.needNum (s : State) : Nat :=
  9 * s.budget * huge * (huge - 1)

def State.needDen (s : State) : Nat :=
  2 ^ s.exponent * (huge + 1) ^ 2

def scan (excluded : Nat → Bool) : Nat → Nat → Nat
  | 0, start => start
  | fuel + 1, start =>
      if excluded start then scan excluded fuel (start + 1) else start

def scanLimit : Nat := 2 ^ 50

def exponentLimit : Nat := 60

def dyadicIndex (composite : Nat → Bool) (d N : Nat) : Nat :=
  scan (fun a => decide (d * 2 ^ a - 1 < N) ||
    (decide (d * 2 ^ a - 1 < scanLimit) && composite (d * 2 ^ a - 1))) 100 1

def dyadicFloor (composite : Nat → Bool) (d N : Nat) : Nat :=
  d * 2 ^ dyadicIndex composite d N - 1

def parentIndex (composite : Nat → Bool) (r : Nat) : Nat :=
  scan (fun k => decide (2 * k * r - 1 < scanLimit) &&
    composite (2 * k * r - 1)) 40 1

def parentFloor (composite : Nat → Bool) (r : Nat) : Nat :=
  2 * parentIndex composite r * r - 1

def removeCost : Nat → List Nat → List Nat
  | _, [] => []
  | d, p :: ps =>
      if 1 < p ∧ d % p = 0 then removeCost (d / p) ps
      else p :: removeCost d ps

structure Choice where
  oddPart : Nat
  dyadicExponent : Nat


def Choice.value (c : Choice) : Nat := c.oddPart * 2 ^ c.dyadicExponent - 1

def Choice.rest (c : Choice) (s : State) : List Nat := removeCost c.oddPart s.tokens

def Choice.child (c : Choice) (s : State) : State :=
  { tokens := c.value :: c.rest s
    exponent := s.exponent + c.dyadicExponent
    lower := c.value + 1 }

def cutoff (s : State) : Nat :=
  ((2 * s.tokens.length + 4) * s.needDen) / (s.needNum - s.needDen) +
    2 * s.tokens.length + 4

def choiceRange (d N U : Nat) : Nat → Nat → List Choice
  | 0, _ => []
  | fuel + 1, a =>
      if d * 2 ^ a - 1 ≤ U then
        let rest := choiceRange d N U fuel (a + 1)
        if N ≤ d * 2 ^ a - 1 then ⟨d, a⟩ :: rest else rest
      else []

def choiceValid (s : State) (c : Choice) : Bool :=
  decide (0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
    c.oddPart * (c.rest s).foldr (· * ·) 1 = s.budget ∧
    s.exponent + c.dyadicExponent ≤ huge) &&
  (c.rest s).all (fun q => decide (q ∈ s.tokens))

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def chargeNum (composite : Nat → Bool) (r : Nat) : Nat :=
  (r + 1) * (parentFloor composite r + 1)

def chargeDen (composite : Nat → Bool) (r : Nat) : Nat :=
  r * (parentFloor composite r - 1)

def roundedCharge (composite : Nat → Bool) (r : Nat) : Nat :=
  ceilDiv (scale * chargeNum composite r) (chargeDen composite r)

def smallPureExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31]

def smallPureCheck (composite : Nat → Bool) : Bool :=
  (List.range 61).all (fun a =>
    if 2 ≤ a ∧ a ∉ smallPureExponents then composite (2 ^ a - 1) else true)

def roundedPureTail : Nat := ceilDiv (scale * 2 ^ 59) (2 ^ 59 - 1)

def roundedPureFinite (composite : Nat → Bool) (N : Nat) : Nat :=
  (smallPureExponents.filter (fun a => decide (N ≤ 2 ^ a - 1))).foldl
    (fun B a => ceilDiv (B * roundedCharge composite (2 ^ a - 1)) scale) scale

def roundedPure (composite : Nat → Bool) (N : Nat) : Nat :=
  ceilDiv (roundedPureFinite composite N * roundedPureTail) scale

def linearMinimum : List Nat → Nat
  | [] => 1
  | q :: qs => qs.foldl min q

def linearLower (N m q : Nat) : Nat := max N (2 * q * m - 1)

def linearIncrement (composite : Nat → Bool) (N m q : Nat) : Nat :=
  max (roundedCharge composite (dyadicFloor composite q N) - scale)
    (ceilDiv scale (linearLower N m q - 1))

def linearRounded (ps : List Nat) (W : Nat → Nat) : Nat :=
  ps.foldl (fun B q => ceilDiv (B * (scale + W q)) scale) scale

def checkPlan {α : Type} (firstLeaf secondLeaf : α → Bool)
    (children : α → Option (List α)) : List Nat → List α → Bool
  | [], pending => pending.isEmpty
  | _ :: _, [] => false
  | 0 :: code, s :: pending =>
      if firstLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | 1 :: code, s :: pending =>
      if secondLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | (k + 2) :: code, s :: pending =>
      match children s with
      | none => false
      | some cs => if cs.length = k then
          checkPlan firstLeaf secondLeaf children code (cs ++ pending) else false

def leafOKLinearDirect (composite : Nat → Bool) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let nonpure := linearRounded s.tokens (linearIncrement composite s.lower m)
  let combined := ceilDiv (nonpure * roundedPure composite s.lower) scale
  decide (combined * s.needDen < scale * s.needNum)

def collectValidChildren {α β : Type} (active valid : α → Bool) (child : α → β) :
    List α → Option (List β)
  | [] => some []
  | x :: xs =>
      if active x then
        if valid x then (collectValidChildren active valid child xs).map
          (fun rest => child x :: rest)
        else none
      else collectValidChildren active valid child xs

def forceChildNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def forceChildTokens {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | q :: qs, k => forceChildNat q (fun q' =>
      forceChildTokens qs (fun qs' => k (q' :: qs')))

def forceChildState {α : Type} (s : State) (k : State → α) : α :=
  forceChildTokens s.tokens (fun ps => forceChildNat s.exponent (fun v =>
    forceChildNat s.lower (fun N => k ⟨ps, v, N⟩)))

def forceChildStates {α : Type} : List State → (List State → α) → α
  | [], k => k []
  | s :: ss, k => forceChildState s (fun s' =>
      forceChildStates ss (fun ss' => k (s' :: ss')))

def eagerChildrenWith (next : State → Option (List State)) (s : State) :
    Option (List State) :=
  match next s with
  | none => none
  | some cs => forceChildStates cs (fun cs' => some cs')

def truncatedDivisors (L : Nat) : List Nat → List Nat
  | [] => if 1 ≤ L then [1] else []
  | p :: ps => forceChildTokens (truncatedDivisors L ps) (fun kept =>
      if p = 0 then kept ++ List.replicate (2 ^ ps.length) 0
      else if L < p ∧ 0 ∉ ps then kept
      else kept ++ ((kept.filter (fun d => decide (d ≤ L / p))).map (fun d => p * d)))

def abundanceFloor (T K : Nat) : Nat :=
  if T < K then T / (K - T) + 1 else 0

def choiceActiveAt (composite : Nat → Bool) (N U F : Nat) (c : Choice) : Bool :=
  decide (0 < F ∧ F ≤ c.value ∧ N ≤ c.value ∧ c.value ≤ U) && !(composite c.value)

def childrenCombinedFast (bad : Nat → Bool) (s : State) : Option (List State) :=
  forceChildNat (cutoff s) (fun U =>
    if decide (s.needDen < s.needNum ∧ U + 1 < 2 ^ exponentLimit ∧ U < huge ∧ 3 < s.lower) then
      forceChildNat (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) (fun F =>
        collectValidChildren (choiceActiveAt bad s.lower U F) (choiceValid s)
          (fun c => c.child s) ((truncatedDivisors ((U + 1) / 2) s.tokens).eraseDups.flatMap
            (fun d => choiceRange d s.lower U exponentLimit 1)))
    else none)

end FleetCertificate

namespace W20CompositeOracle

def properFactor (n d : Nat) : Bool := decide (1 < d ∧ d < n ∧ n % d = 0)

end W20CompositeOracle

namespace Force127Oracle

private def seedAt (i : Nat) : Nat :=
  let blockIndex := i / 32
  let word : Nat := (if blockIndex < 16 then (if blockIndex < 8 then (if blockIndex < 4 then (if blockIndex < 2 then (if blockIndex < 1 then 0x1000c30050820c00020000010041803040c4042005000000 else 0x11c40890421041010800420800820460000c9100001000) else (if blockIndex < 3 then 0xc00810800000c30850c400a1c01c40830010820c4002200 else 0x1040c30811400c1000001002180104102101082084081006)) else (if blockIndex < 6 then (if blockIndex < 5 then 0x8000900304114c2490010410802c3007007000006000002 else 0x14f048183000140000041140005080085082202041000082) else (if blockIndex < 7 then 0x1410010000001400921c10020400c21020042801840c2 else 0x1020100030800100c00c20020c00030010811030c02811c0))) else (if blockIndex < 12 then (if blockIndex < 10 then (if blockIndex < 9 then 0x1030040402c01030040000831800c6000300085000002180 else 0x700008208308314608a1000090800800c30033c9000080) else (if blockIndex < 11 then 0x1020811c21830800c00000010c00020c10040420010c2100 else 0x831400c70041060c11c00c50433050840420c0004045243)) else (if blockIndex < 14 then (if blockIndex < 13 then 0x18018500000110c0060800020800041c01400821060820c3 else 0x1441060800c214f0400c024218604804510600028c242) else (if blockIndex < 15 then 0x10c20d11851010d30000030020000470071440001010c0 else 0x204000100030418d581143009004201345009104000006)))) else (if blockIndex < 24 then (if blockIndex < 20 then (if blockIndex < 18 then (if blockIndex < 17 then 0x18010000b28b00120628314000e100003006040003002042 else 0x2801001cd1000010800000840cc08010100a100000190182) else (if blockIndex < 19 then 0x805061001000020c00c0003081040083001004159180424 else 0x3011400800045400010020010c009c00300b10a111244141)) else (if blockIndex < 22 then (if blockIndex < 21 then 0xc65430c50401450c200008000208108200424c080 else 0x10040010e2c0003080001140205090040200080005000083) else (if blockIndex < 23 then 0x2802802440062822c00490000840040400c2141040081145 else 0x8320d1001810012820021081ca1801c01091840c1040080))) else (if blockIndex < 28 then (if blockIndex < 26 then (if blockIndex < 25 then 0x2c01081801c11c21800001001020030003c02000841000c0 else 0x1200d0c50c00850c30820000880002452cb0070942991c7) else (if blockIndex < 27 then 0x1051020c00030cf1c84490871060020022803802c028000e else 0x141010032092480c62c42420002032c22852800c77c4181)) else (if blockIndex < 30 then (if blockIndex < 29 then 0x98218310e18a0011c40902400121001c3145000300002005 else 0x1020191806d51c108a0040881c8005040108002083002205) else (if blockIndex < 31 then 0xa1c640208300410004a00d24020014604000a089085080 else (if blockIndex < 32 then 0x10204034800200b4821000010c0008006146003400001306 else 0x51800000041830c064411000f0061c5082))))))
  (word >>> (6 * (i % 32))) % 64

private def indexAt (i : Nat) : Nat :=
  let blockIndex := i / 32
  let word : Nat := (if blockIndex < 74 then (if blockIndex < 37 then (if blockIndex < 18 then (if blockIndex < 9 then (if blockIndex < 4 then (if blockIndex < 2 then (if blockIndex < 1 then 0x480001400000a90000000402018270400000092000000dc0009c8603c00000b3000d8000004e00e else 0x55828060040000501803b62dc4e40007b0e0000426800aa8000000b188093e000008150004fb1001) else (if blockIndex < 3 then 0x1b0441c9d800002e5abc00000000240000c00148050040000c0200000004000000019c0003c00 else 0x8081140000000000010740500000000010140a07c01090010b800000000000000002004000c80b)) else (if blockIndex < 6 then (if blockIndex < 5 then 0xcd0000000004e0080000007000026f800a483302833b0803028001d0000001704c08000005c004 else 0x1401b549e0001100000001230b000000ef0200000005284004503100000000070b8010055100cd4) else (if blockIndex < 7 then 0x1d53e2000003c0128800b8a1a000030000000001004350040603291000070000005c080040001ced else (if blockIndex < 8 then 0x1d8700040006860004705800018030004717c01000000042b000011f40b0140400000000026e82a else 0x33002002b300111a780200c0003aa908400018020041207c03c340500400150004114b00c057e029)))) else (if blockIndex < 13 then (if blockIndex < 11 then (if blockIndex < 10 then 0xac00000350c4000040e0000800055014000000400400058ec01c410007f01402054060640100423 else 0x4400004014bc0058004000000010d01000034300002804c050100007c08000013a0080043b00135) else (if blockIndex < 12 then 0x2948d16c0001c4d05c000d00c0580101841008240000f0dc000500b00c00000000000007800002ab else 0x10000080000100c0000c0e034000000004c0001003018010a00f09007c5c00000000380a0ec06)) else (if blockIndex < 15 then (if blockIndex < 14 then 0xc9d55eceb540000080f42d290000000400000093561b0001001000048db8d8000011b0001b00003 else 0x4070540000cea0781200410280940500000c01011120a800000000008501c0067c020040500012) else (if blockIndex < 16 then 0x264000b5730101e000060000300c010401c0023900000004000000000183168190000008c04ad400 else (if blockIndex < 17 then 0x40000c1003800004ad0085702400000121e40a09955000741c8000000000000004f20000039400 else 0x8400b200f000000380008c42001083600100c000cc000600012d34041400b4010a4000888f00400))))) else (if blockIndex < 27 then (if blockIndex < 22 then (if blockIndex < 20 then (if blockIndex < 19 then 0x50c006540015c01000010040002c0000000004000102100003000f904007004013dc080009906800 else 0x3c0a000001040073806004020000900d44024001f2da4dc070382506e78000001ac4f0dc1b02c00) else (if blockIndex < 21 then 0x800200c0000c00470005bc00000c10100000c0004e710003b0300000012010120500100c0064400 else 0x1004002ac000a5598130008004800006095700303800000be4ec0020066009220000002002000c8)) else (if blockIndex < 24 then (if blockIndex < 23 then 0x6532ee0c4054100600158018001102a8c800b9c3f000010006c00000000006dc0201c0707028 else 0x2dfe0004140c01944030100a190070540100801004086d1a893c00000000200b00ae3108010700e) else (if blockIndex < 25 then 0xd00001405001420040030c000000202c03bcc0c4fc030ec0a068006280400000000500ac0000002 else (if blockIndex < 26 then 0x40e0180000adf020203ec75014007d9686741b0004c04e420140000c000428969c002ac0022425 else 0xa1c0d034007e801000010000000c01010010004c0000b0c03b000000061800006454000003500014)))) else (if blockIndex < 32 then (if blockIndex < 29 then (if blockIndex < 28 then 0x9014000005001c0001c0700000624130201000000000413480006c0000000000050e00f00000 else 0xaab409c190100a060cd0002002c440000d01403005fc018050001c0000200806040000000200400) else (if blockIndex < 30 then 0x202c0000000001b90d084002d60000002004000000003100040214000b307024030280902c05 else (if blockIndex < 31 then 0xc000000001001c702033801aec00bd43ba000031175000da00c0310400000042380300021004ba else 0x89f3046ed0004104800000600ac000001a0002e03400000c338cb40000245c060108d0100100d27))) else (if blockIndex < 34 then (if blockIndex < 33 then 0x144000000300000000030000a000270280db800e000040001a0b406ad81302018000000000100004 else 0xbe680000000000030018a80000000000000001100402000740799600c0600c00000008e0007b428) else (if blockIndex < 35 then 0x187000000aafc02800000bd000021040003403020000040295c240341506c0000db10040700413 else (if blockIndex < 36 then 0xa9300c180010e000030cd770004000004010000000300000000000200a000000026e1bc0967829 else 0xa3c00004000102a00800002ce000006c048000000025f0000f8900001000000cd98a1c02c0000888)))))) else (if blockIndex < 55 then (if blockIndex < 46 then (if blockIndex < 41 then (if blockIndex < 39 then (if blockIndex < 38 then 0x4000002c00000390c70000480d6a00305000139cc01084070c800010160040a010000040001800 else 0x578223641f001e8c44010000032400034003862200a28000ffc00020980000000078250c46401d05) else (if blockIndex < 40 then 0x400000000240102401a80000004a0a2e600c000380018a690440009c000001c00008 else 0x44000080200406001ca17aa300050000000040000000050a800000008096180000014086a83d800)) else (if blockIndex < 43 then (if blockIndex < 42 then 0x40bf01c00004020240064ab70003c00122000026140113809298109340f004030c8c81442e02800 else 0x10006f000507500300003002f210401000000040a00009000000000a00806000000100100248) else (if blockIndex < 44 then 0x80b00c0003000004040980b0023d0000007000008030000900c1e00003000000ac002ec068f9a4 else (if blockIndex < 45 then 0x50383601c01000020080102c110000101282be0640003e020002880074c0c0420e818000280d else 0x5d0000680111c9e01802030010740108d4700006008199b0029d00074800721f0604029a80000000)))) else (if blockIndex < 50 then (if blockIndex < 48 then (if blockIndex < 47 then 0xc0130080e0080c010000000a4240005c2d00000070070c00022c4a0002409898000010000000000 else 0xc200400000020000000000998000000421c0335c070000300aa205800048140009c016be0080a) else (if blockIndex < 49 then 0x1c5e0040d00cc0006a7004000f00000153011da08c00000030400000a020040001d986a40103c00 else 0x1001044010002600001015d6490010000007003014020a4070cae90162e00001014ee0000800000)) else (if blockIndex < 52 then (if blockIndex < 51 then 0x784b806800804b8002cc00000000000001d01002498110000100001120050200003187000000700d else 0x251f00c0002800008000bc0020000000c100e1202401003131b400000530003000c0600c0300407) else (if blockIndex < 53 then 0x11058220002302c5a4840001c496fc07010140014a000000000000c00028000017c0000000003 else (if blockIndex < 54 then 0x6640b0081a00000040000000002804a5c000400b0f8360401204c36320000080a0d28b0000100c55 else 0x964f4000a43e14000038015a8019500b000032d71b7c80b0003b15800001af4c06f))))) else (if blockIndex < 64 then (if blockIndex < 59 then (if blockIndex < 57 then (if blockIndex < 56 then 0x4031f800000000fc340080000000004030e400000480701f09b1000c035fc08010011947b00302 else 0x180798c0063c00000762bd640ca7f000001900d03c000004f04c00000000218800275000000367e) else (if blockIndex < 58 then 0x64000a7000020084100d320000100001008020000065c00ba800024070000500029 else 0x2402000162401f0000057c02000018ed5c64e340180001800000000500000009004a48dcc5)) else (if blockIndex < 61 then (if blockIndex < 60 then 0x1c140240b26800c641c00c00028000280200002ab800000000040010802760cf008020b81f0b58c else 0x968200080901004000011a00a00c000000026c070041d0000184caa419ac12c0000009004030000c) else (if blockIndex < 62 then 0x3400700000024050009f0012e109190fe9c00004770000b4000000001c027c41f00003054000b803 else (if blockIndex < 63 then 0x351e400000000044501000000880000100410118d10680504c07c60030000100000028020000e else 0x37006ac8020057a004010080296c000097a168071981f0081900c02000070097100009000010180f)))) else (if blockIndex < 69 then (if blockIndex < 66 then (if blockIndex < 65 then 0x8003d00000c0201c02018330041a01c6d015e443005000110000b0080001801026841300300400 else 0x208001b800204030410c00c0109800000300b800000932340015d1a00000000050001a0093f00004) else (if blockIndex < 67 then 0xbc431e000054000011300cb05b4030000a002150000700018004f00000f000001d0000900101400 else (if blockIndex < 68 then 0x1741543c00000010101c0ec04150025494f00c012902d900010480f00002062230001a0049c00001 else 0x180305000000b6000110180000000984001344d1c56c00004000077280b02800a90200000000400))) else (if blockIndex < 71 then (if blockIndex < 70 then 0x2dc0700001010000286a00c0001023004020000800c0055cd3001c90030600008008086ec3a02000 else 0x49dba000044670025eb50008fc000740000000008000003c0000005802000010080d000000c801) else (if blockIndex < 72 then 0x180b07c0001ed9004231dc040001a0200035c128f0020062b0100a06ca00a27241c00058000c818 else (if blockIndex < 73 then 0xa5800006b9160000000c0001101c00014000041b0240000401000a0bf80000004004030000010802 else 0x3a404018061f40100c009bc000540a001fd0bc3a00003844000043a148100004870a2700e41))))))) else (if blockIndex < 111 then (if blockIndex < 92 then (if blockIndex < 83 then (if blockIndex < 78 then (if blockIndex < 76 then (if blockIndex < 75 then 0x4000240400005000070000300002022770140e00c6c0001127c00001d0000000000000c0600c39 else 0x800000b5910f1000280080000ec930c0002c00274003592d008140100200004025d7001a502000) else (if blockIndex < 77 then 0x1c1f008024cc0000c00020010000005001020010000107818014000000e098180001f068390380c else 0x1b000000300900071002100100101074008460000003c0010e98bc400b3451024430000003802)) else (if blockIndex < 80 then (if blockIndex < 79 then 0x800100001080104d2c08c1f0040500c2c0000301c000001500924020070380047400b2c220521d else 0xc04c03028580001eaf000000013fc000000900e16008000d40b0024700026000561b80001002) else (if blockIndex < 81 then 0xcc0000008008000000000d5a23810008015200e0001f19038a34017780101006006200080000000 else (if blockIndex < 82 then 0xc07042cf0d80068c3f0000887c95014011f00e000145bc0402409028010158b000220022500000 else 0x2014010040222009594000001518800c28098c400001190000200000014045f41500408006c5)))) else (if blockIndex < 87 then (if blockIndex < 85 then (if blockIndex < 84 then 0x77c12000000b4064780914c0000c0d5c8ac048120000001400000000001010c94278076680000c00 else 0x5400000004ec330108f0000000c190141e00002000830004300301160030a00509000088000040e) else (if blockIndex < 86 then 0xc0000948a005a6000000580001c6e0000001c00008970080000c1e58c000004800000684010b808 else 0x4141f41a0009f000091a8120140c00003002d10140c00802194000080500407040030d40001805)) else (if blockIndex < 89 then (if blockIndex < 88 then 0x3300006000050016b0700e0181573d80000032044e01000000050000507000408000005303c03 else 0x6002000000004900c43000000000700a2900400028000041d000000085516c2a7fddd000000096e) else (if blockIndex < 90 then 0x80100800000111988b12c000002100f151040007c0037c000000000800001e900c08000f12b804 else (if blockIndex < 91 then 0x245104a0c00400008107e400174008d41e0000001424030190000402cde004000f1ec0fc0001402 else 0x4400000000000002c00b840000000010000002606c0c00807010000025301002000000000d00c04))))) else (if blockIndex < 101 then (if blockIndex < 96 then (if blockIndex < 94 then (if blockIndex < 93 then 0x401019744000002b00000000fd51af000000040080001000003020400740e1c002000f000003 else 0x1c81600004b5c0d0a8004da7c0262100000000000000c000010000001c00000002780107c0000000) else (if blockIndex < 95 then 0x200a0482421007be8d605c700600d000030000200017bf45300c018c00070402170e30140100808 else 0x35360002c000001764500000000004f4122a0588b40016001000000441c0900c11408000b300c05)) else (if blockIndex < 98 then (if blockIndex < 97 then 0x7a8063c00000c0111000001ad0340010800020000080700000054010341b01801035040180300401 else 0x5124430305eb01c1c0302a0000000007000a701003000060000600000000000841b0000a0e830) else (if blockIndex < 99 then 0x81e00064ca940022c0009c991e40400000078030000076e850040200004000e70000000403a553c else (if blockIndex < 100 then 0x402000000000100000538000602700000000004f4000655992c0000b16000f6000160440101c08 else 0x2f70840c0040a7180000001001f54300002c4c0000200005a98001242a0300008dcc01420)))) else (if blockIndex < 106 then (if blockIndex < 103 then (if blockIndex < 102 then 0x30000300000018080244f0011caf400000030c40000e2f0a61e0ec000100009d8db000a03430 else 0x183040700000000051197e0041000000000010100d0180c002ca1ec4c0ba33004000000114c01) else (if blockIndex < 104 then 0x3af912c1a0000201c17000004c42b00c020b400000000000000c04001bd4b423000000581d03401 else (if blockIndex < 105 then 0x7340000c000240032c490a40000d7800005001aa27c12002591c800000031800d0000103400c0c88 else 0x2dc000040000001008010083431800064010080f22c00a4000000000000002050000230780d72c00))) else (if blockIndex < 108 then (if blockIndex < 107 then 0x30040000200019366db258006f1e300214002eb0082c000fab05b51b80000001000080000000005 else 0x800000000030500504c1aa840c974310000400c000000f02c00002b800005000000056200190) else (if blockIndex < 109 then 0x174020000203c0b2000b09800000009f400002070001100073b48005a41b00001000060000700096 else (if blockIndex < 110 then 0x1c00019788000c40f17c02004030b400003095e40034c000010a000005d8005c007014210003a else 0x3e01c379ec0b00006000000453a0c400024040000100c00000010041800000898910d00100003)))))) else (if blockIndex < 129 then (if blockIndex < 120 then (if blockIndex < 115 then (if blockIndex < 113 then (if blockIndex < 112 then 0x1dc27328830012a00005070210485a00015104fc02dee0700700608224000000d9700a1240001804 else 0x1800000050101718801040010031a1e477b0c04000b30359b000021003d00000000000068a) else (if blockIndex < 114 then 0x8c00068260000259e990005c000003c0070002a03c0500000008039e652256b009c0000000 else 0x202c8a0c0000001f0001d0b12139009024ef00005834041ec000000b0140c940010000400062)) else (if blockIndex < 117 then (if blockIndex < 116 then 0x314500000002bf0000003c032980204f142a00029c000840305c00004162e4000cc1407edd00000 else 0x60610003d0080c000a700c000000000000054023d40000ceb2f000c3c140000b0b001000000080a) else (if blockIndex < 118 then 0x1c18000550001203c000000100456000102a4190000a01007651c40001f670020040030c2d else (if blockIndex < 119 then 0x10800000050001700c380480000816000000141e011c510800001e50200071d5d048ac000286b800 else 0x6ac6a86466004c202000010000440a28c040020b0001e000001e40383c02018181cc03)))) else (if blockIndex < 124 then (if blockIndex < 122 then (if blockIndex < 121 then 0xac0a000000000000008040040000802431000e20029b0008c26c06000000186c000021d001001b8 else 0x15064040000b00001010000000004000002670240a000a909c0400007002c60507a0000100000) else (if blockIndex < 123 then 0x7000000000a03c453bc0e03c0002004000120083800001000001001500400010000070c01a9d else 0xa51c300003000100000100000014000000001800041200000000c040640600037020000000004001)) else (if blockIndex < 126 then (if blockIndex < 125 then 0x1b00001010000016b00000000f9034000040d024060040d02c000000f19400460004000200670 else 0x1b305c1a00424044040002c0380000407a6800032ef00c0c000000700a0026b040010030b002c7) else (if blockIndex < 127 then 0xec13050000000a04803001610000000e4e0041713800008020000004e8e0000c000014a00704c93 else (if blockIndex < 128 then 0x100c0000c6103000000000000204c0992442000010000300a6d01417000030000500141 else 0xbc0007400011010000000013000010080d1681106c0000000008070a82208400000b10001d0c000))))) else (if blockIndex < 138 then (if blockIndex < 133 then (if blockIndex < 131 then (if blockIndex < 130 then 0x21bc1e02004000020001600400990060000000c010965802c0000003000f106003000000382f else 0x720000003800005ef012467d0070140f06c04004000040300000a200820c1e000001940318643) else (if blockIndex < 132 then 0x3740010405019a20000300c1402c00138027644c000000000000000014000000b6d8000146901000 else 0x30015b0182c02c01050000000d79c00954000044000402004031440600c010012504c0004401)) else (if blockIndex < 135 then (if blockIndex < 134 then 0x1000000001000331080406000000050595fb400017000000000014d0800400c0004c04002ba26000 else 0x1e00009000000040702c000004d0f6f418c060002900002002b10000600000000000503b) else (if blockIndex < 136 then 0x9e80000a4a070001700003c025602d0800803c0607c100002000000000640018e000590004400000 else (if blockIndex < 137 then 0xd00000c0802c0400402000ef0040000800000e6038000205228c19000000006945954700900022c else 0x3b00400050030f00304402174290000b0042900801018010740001c0100014)))) else (if blockIndex < 143 then (if blockIndex < 140 then (if blockIndex < 139 then 0xdcac05c0f7ec0b168d500000040001080007810a30060000345c0003c0204400000090051700000 else 0x40000002014fe0000a0540785c020acba0001d00c12004040040601d210608c0000750de609007) else (if blockIndex < 141 then 0x202e4000000600000002ff000000000a000500014b01c0200023000720000d0000c02c276c804 else (if blockIndex < 142 then 0x22808010b8002e400000000040000c1020a0001400001008020380160800c1026280000000100000 else 0x281000000000405001006de05000a0cf3037120e0122c8004400000000994080101f054000b401))) else (if blockIndex < 145 then (if blockIndex < 144 then 0x4000023ac20be0a8007dc0003c0400a00006fb000e01941200434000450000b02404002f60d807 else 0x3c01000000000000a01c009800100c00002041c008068082f4000005900000a7c020012e00c02) else (if blockIndex < 146 then 0x868149000af0141e000090240000000000050006300433000130000595800000020140104000 else (if blockIndex < 147 then 0x13418b4c150080000810002050880000800140002981700447bb0be0000b0340d0282d000013202a else 0xa14c000000f0000000000010014ad846bc7d00ead))))))))
  (word >>> (10 * (i % 32))) % 1024

private def factorAt (i : Nat) : Nat :=
  let blockIndex := i / 32
  let word : Nat := (if blockIndex < 12 then (if blockIndex < 6 then (if blockIndex < 3 then (if blockIndex < 1 then 0x4e800025c00012a00008b000044800020c0000fe00007100003680001ac0000ce00006500003080001640000a600004f000024800011c00008600003d00001d80000d400005e00002b000014800009400003e00001d00000b800004c000022000000 else (if blockIndex < 2 then 0xad800054400029600013d00009c80004dc00026600012500008d800046400022a00010f000086800041c0002020000fb00007880003bc0001d20000e5000071800037c0001a60000c7000062800030400017e0000b500005980002b400014e0000a3 else 0x11180008740004160002090000fe80007dc0003e60001eb0000f3800077c0003a60001cf0000e680007240003820001bb0000db80006c400035e0001a50000d1800066400032200018d0000c280005fc0002f60001750000b7800059c0002c200015d)) else (if blockIndex < 4 then 0x1828000c040005f20002f50001778000b9c0005c60002dd0001678000acc0005560002a50001508000a5400052600028d0001438000a040004ee00026b00013480009940004be00025900012b800094400049600024100011d80008e400046600022d else (if blockIndex < 5 then 0x21380010940008360004070001fe8000fec0007e20003e50001ef8000f440007960003c70001d98000eb400075200038f0001bb8000dcc0006e200036d0001af8000d6c0006b200034700019e8000cec00066e0003350001958000ca400063a000313 else 0x2c08001594000aba0005570002a880014bc000a5200052700028d800145c000a1600050900028180013fc0009c20004d5000267800133400098e0004b1000254800128c00093a00049300024580012040008fe00046300022a800113c00088a00043f))) else (if blockIndex < 9 then (if blockIndex < 7 then 0x35c8001ab4000d4200069d0003428001a0c000cfe00065b00032a800194c000c9a00064900032380018bc000c5600062300030f800185c000c1a0005fb0002f38001754000ba20005cf0002e580016fc000b660005ad0002d3800167c000b2a000593 else (if blockIndex < 8 then 0x46e800236c0011960008c300045f80022f400114a000883000428800210400107e000827000411800203c000fee0007eb0003e98001f3c000f9a0007c30003cf8001e74000ee600076d0003ab8001d44000e6e00071f0003848001bc4000db20006c5 else 0x5968002bcc0015e2000ae50005678002b0400156a000aab0005548002a7c001526000a7f00053d800298c0014c2000a3d00051c80027f40013c600098f0004b8800255400128600092f000492800248c00123a00090700047c80023d40011de0008e1)) else (if blockIndex < 10 then 0x710800385c001bfe000dfd0006f28003634001b0e000d21000687800340c0019e2000ce500066380032ec001966000c9100064480031dc0018e6000c4100061880030bc001822000c0b0005fa8002f7400179e000bb70005cd8002e340016a2000b3f else (if blockIndex < 11 then 0x8cd80045bc0022c600114500088a80044140021fa0010f300087880042c400213a00109100083480040f4002006000fef0007ec8003f44001f76000fb50007d38003e8c001f2a000f590007a98003d3c001e52000eef00075b8003a54001d1e000e4b else 0xb368005954002c8a001609000acd80055ac002aca00152b000a8f800539c0029aa0014cb000a3a80051bc00289a00143b000a1780050840028360013eb0009e18004eec00273e00138b0009ae8004cb400264e00130700096880047ec0023a20011c5)))) else (if blockIndex < 18 then (if blockIndex < 15 then (if blockIndex < 13 then 0xd978006c8c00360a001ac9000d5c8006ac40034d20019db000ce3800668c003326001949000c6c800631c00315a00188f000c2680060ec00306a0017b9000bd98005e54002ef6001741000b918005be4002db60016d9000b698005af4002cea00166f else (if blockIndex < 14 then 0x10b9800857c0042b600214100107d800817c003fce001f99000fba8007d9c003e72001eef000f628007a3c003c9a001e17000f09800781c003bea001da5000eca800748c0039e6001ca3000e2780070f4003856001c09000dec8006e9c003706001b37 else 0x1535800a9540053e60029c30014ae800a37c00510200285d001428800a06c004fa20026ef0013598009784004b560024f700126b800928400487a0024190011ca8008e3c0046d60023270011858008bb4004546002267001101800877400438e002197)) else (if blockIndex < 16 then 0x1b5c800d9ac006bba003551001a45800d0dc0068320033eb0019bf800cb2c00651a00321d00190b800c7fc0061fa0030550017d2800bc9c005e22002ea5001749800ba14005c7e002e25001701800b804005a76002c770015c6800acfc0055f6002ab9 else (if blockIndex < 17 then 0x259d801295c00923e0048ef00244b801189c008b5a0045a30022508010c7c0084b60042530020b2800ff74007ebe003f3d001f2b800f704007b56003d43001e4b800f044007736003b39001d7e800e96c007496003a1f001c5b800e1c40070960036f7 else 0x316e801899400bf9e005f63002f15801783400b90e005c4b002db38016c3c00b45e005827002be88015d1c00ad1e005689002b418014ffc00a73e0052eb0028d080144d400a0a6004fbb0027d28013ba4009d6a004e670027298013544009a52004d0f))) else (if blockIndex < 21 then (if blockIndex < 19 then 0x4c6780247cc01228a008fe100470a8022c84010aa20084e30042578020fb40106820081c70040a980201dc01007e007b71003d2b801e6dc00ee06007507003899801bf4c00d966006c2b0035af801a00c00cfca0067850033b78019c6400c6ee006305 else (if blockIndex < 20 then 0x692c8032204018ffa00c6dd00625b8030f440186fe00c1790060958030404017eba00bb69005d8f802e6b401723600b6e1005ab9802d52c01698200b3770056ff802af14014ff600a6bb00529a80287ec0141e2009f2f004f47802765c01373e0099f1 else 0xc65c805fad402c78e0156bb00a7d680533b4028f660145c900a1b1804f26402767a012f3100959d804a044024c320123d9008fc68047ccc02304e010f0700862d8041c3c01faaa00fc61007adb803b7c401d84200e80100717f8037cf401bcfa00dc85)) else (if blockIndex < 23 then (if blockIndex < 22 then 0x1582480a50ac0527de0291d901489e809fd7c04eb6202500901200c808ff44047f1a0238e5011ade808990c042dde02162f0108388083e9403f19a01ee0900f63f8079a8403c41e01db5700e06a806e824036f8201b51500d1dc80666ec03253a018d75 else 0x29930814a7dc0a47ce0519d90286438136ea4096c9a049f79024a5e811cd7408c132041bb501f0ad80f05a40737b60394b101c17c80dbfbc06cfd60361b701a5bb80d0f6406565a030cfb01841080c1eac05df2e02e9270171f680b7e0c058c9a02beef) else (if blockIndex < 24 then 0x9c35684bcd4c25b2fe0eac4d0713f7837b79c1ae0ae0c62ab05e72882e49e41605be0abf2f052aea82805bc128d2208d6bf04443081f375c0f367a07444903a17281bfa840df6960667cf032706818dd440c65f60611b90303b3817e75c0b6cea0540c7 else 0x1505b337b76f8a4d744d17dcea6c762d2e64b494ba894a54ade4eb06b25c03e921f4ec7858d238eec51c41f28d57b1c55cb0a2551991191dd88bce2c4128161eeff30f169287332c438e2ce1aaa4b0ce7ed85f98242c82b2149383)))))
  (word >>> (25 * (i % 32))) % 33554432

private def candidate (n : Nat) : Nat :=
  factorAt (indexAt ((n % 4721 + (n / 4721 % 4720 + 1) * seedAt (n % 1049)) % 4721))

def isComposite (n : Nat) : Bool :=
  ([3, 5, 7, 11, 13] : List Nat).any (W20CompositeOracle.properFactor n) ||
    W20CompositeOracle.properFactor n (candidate n)



end Force127Oracle

open FleetCertificate Force127Oracle

def next := eagerChildrenWith (childrenCombinedFast isComposite)

def leaf := leafOKLinearDirect isComposite


namespace DirectForest
inductive Accepted : State → Prop where
  | terminal (s : State) (h : leaf s = true) : Accepted s
  | branch (s : State) (cs : List State) (h : next s = some cs)
      (covered : ∀ t ∈ cs, Accepted t) : Accepted s
private abbrev Safe := Accepted

private def S (ps : List Nat) (v : Nat) : State := ⟨ps, v, ps.headD 0 + 1⟩
private abbrev Every (xs : List State) := ∀ s ∈ xs, Safe s
private theorem Z : Every [] := by simp [Every]
private theorem C {s : State} {ss : List State} (h : Safe s) (rest : Every ss) : Every (s :: ss) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact rest t ht
private theorem L (ps : List Nat) (v : Nat)
    (check : leaf (S ps v) = true := by decide +kernel) : Safe (S ps v) :=
  Accepted.terminal _ check
private theorem R (s : State) {cs : List State} (covered : Every cs)
    (check : next s = some cs := by decide +kernel) : Safe s := by
  exact Accepted.branch _ _ check covered
private abbrev B (ps : List Nat) (v : Nat) {cs : List State} (covered : Every cs)
    (check : next (S ps v) = some cs := by decide +kernel) : Safe (S ps v) :=
  R _ covered check
private abbrev za : Nat := 191
private abbrev zb : Nat := 131071
private abbrev zc : Nat := 281
private abbrev zd : Nat := 524287
private abbrev ze : Nat := 8191
private abbrev zf : Nat := 24571
private abbrev zg : Nat := 16381
private abbrev zh : Nat := 1048573
private abbrev zi : Nat := 262111
private abbrev zj : Nat := 383
private abbrev zk : Nat := 4194271
private abbrev zl : Nat := 524221
private abbrev zm : Nat := 786271
private abbrev zn : Nat := 1123
private abbrev zo : Nat := 24481
private abbrev zp : Nat := 16777183
private abbrev zq : Nat := 1048447
private abbrev zr : Nat := 3967
private abbrev zs : Nat := 429367
private abbrev zv : Nat := 6121
private abbrev zw : Nat := 3061
private abbrev zx : Nat := 1568767
private abbrev zy : Nat := 7927
private abbrev zz : Nat := 2096893
private abbrev zA : Nat := 144061
private abbrev zB : Nat := 67108351
private abbrev zC : Nat := 98047
private abbrev zD : Nat := 12241
private abbrev zE : Nat := 7933
private abbrev zF : Nat := 63463
private abbrev zG : Nat := 143743
private abbrev zH : Nat := 33554167
private abbrev zI : Nat := 63487
private abbrev zJ : Nat := 97927
private abbrev zK : Nat := 783487
private abbrev zL : Nat := 72031
private abbrev zM : Nat := 2147483647
private abbrev zN : Nat := 253951
private abbrev zO : Nat := 12534271
private abbrev zP : Nat := 1531
private abbrev zQ : Nat := 48991
private abbrev zR : Nat := 2031103
private abbrev zS : Nat := 743
private abbrev zT : Nat := 4583
private abbrev zU : Nat := 33548287
private abbrev zV : Nat := 144103
private abbrev zW : Nat := 507901
private abbrev zX : Nat := 1015423
private abbrev zY : Nat := 391711
private abbrev zZ : Nat := 3371
private abbrev zaa : Nat := 2251
private abbrev zab : Nat := 18013
private abbrev zac : Nat := 2971
private abbrev zad : Nat := 536866807
private abbrev zae : Nat := 1149943
private abbrev zaf : Nat := 23767
private abbrev zah : Nat := 25100287
private abbrev zai : Nat := 6143
private abbrev zaj : Nat := 34843
private abbrev zak : Nat := 50200573
private abbrev zal : Nat := 9199543
private abbrev zam : Nat := 126943
private abbrev zan : Nat := 380383
private abbrev zao : Nat := 588775423
private abbrev zap : Nat := 8123383
private abbrev zas : Nat := 50200543
private abbrev zat : Nat := 786431
private abbrev zau : Nat := 95071
private abbrev zav : Nat := 2297
private abbrev zaw : Nat := 11887
private abbrev zax : Nat := 13487
private abbrev zaz : Nat := 12123151
private abbrev zaA : Nat := 36671
private abbrev zaB : Nat := 400504843
private abbrev zaC : Nat := 278743
private abbrev zaD : Nat := 380287
private abbrev zaE : Nat := 6007
private abbrev zaF : Nat := 1487
private abbrev zaG : Nat := 783421
private abbrev zaH : Nat := 73327
private abbrev zaI : Nat := 16248823
private abbrev zaJ : Nat := 519962623
private abbrev zaK : Nat := 9007
private abbrev zaL : Nat := 1566847
private abbrev zaM : Nat := 11903
private abbrev zaN : Nat := 393143
private abbrev zaO : Nat := 190207
private abbrev zaP : Nat := 379501
private abbrev zaQ : Nat := 2338603
private abbrev zaR : Nat := 12535807
private abbrev zaS : Nat := 219640831
private abbrev zaT : Nat := 8126431
private abbrev zaU : Nat := 293311
private abbrev zaV : Nat := 5827
private abbrev zaW : Nat := 1610283007
private abbrev zaX : Nat := 760567
private abbrev zaZ : Nat := 195967
private abbrev zba : Nat := 53951
private abbrev zbb : Nat := 146683
private abbrev zbc : Nat := 26947
private abbrev zbd : Nat := 759001
private abbrev zbe : Nat := 194946313
private abbrev zbf : Nat := 200548351
private abbrev zbg : Nat := 1518007
private abbrev zbh : Nat := 18445183
private abbrev zbi : Nat := 6267367
private abbrev zbj : Nat := 6086623
private abbrev zbk : Nat := 48676351
private abbrev zbl : Nat := 8126401
private abbrev zbm : Nat := 4603
private abbrev zbn : Nat := 3043063
private abbrev zbo : Nat := 9388031
private abbrev zbp : Nat := 438271
private abbrev zbq : Nat := 47533
private abbrev zbr : Nat := 8909881
private abbrev zbs : Nat := 863231
private abbrev zbt : Nat := 589298587
private abbrev zbu : Nat := 569137
private abbrev zbv : Nat := 25083391
private abbrev zbw : Nat := 295122943
private abbrev zbx : Nat := 1151
private abbrev zbz : Nat := 2269843
private abbrev zbA : Nat := 24338143
private abbrev zbB : Nat := 23773
private abbrev zbC : Nat := 68718952447
private abbrev zbD : Nat := 6737
private abbrev zbE : Nat := 109567
private abbrev zbF : Nat := 200555743
private abbrev zbG : Nat := 3047167
private abbrev zbH : Nat := 1521133
private abbrev zbI : Nat := 1518001
private abbrev zbJ : Nat := 1073733343
private abbrev zbK : Nat := 110107903
private abbrev zbL : Nat := 779024383
private abbrev zbM : Nat := 3452671
private abbrev zbN : Nat := 3145721
private abbrev zbO : Nat := 50145301
private abbrev zbP : Nat := 109819651
private abbrev zbQ : Nat := 380777
private abbrev zbR : Nat := 16252861
private abbrev zbS : Nat := 2147477503
private abbrev zbT : Nat := 18771967
private abbrev zbU : Nat := 37429123
private abbrev zbV : Nat := 775881727
private abbrev zbW : Nat := 4159700983
private abbrev zbX : Nat := 761567
private abbrev zbY : Nat := 798796808191
private abbrev zbZ : Nat := 32505727
private abbrev zca : Nat := 12144031
private abbrev zcb : Nat := 219133
private abbrev zcc : Nat := 107903
private abbrev zcd : Nat := 3135487
private abbrev zce : Nat := 1604445943
private abbrev zcf : Nat := 389410807
private abbrev zcg : Nat := 568033
private abbrev zch : Nat := 2229943
private abbrev zci : Nat := 137422045183
private abbrev zcj : Nat := 50138623
private abbrev zck : Nat := 1099503239167
private abbrev zcl : Nat := 6899657
private abbrev zcm : Nat := 55245823
private abbrev zcn : Nat := 48748801
private abbrev zco : Nat := 36767
private abbrev zcp : Nat := 190391
private abbrev zcq : Nat := 74907907
private abbrev zcr : Nat := 2276551
private abbrev zcs : Nat := 65011447
private abbrev zct : Nat := 82437127
private abbrev zcu : Nat := 802193407
private abbrev zcv : Nat := 1288103
private abbrev zcw : Nat := 3036001
private abbrev zcx : Nat := 40231
private abbrev zcy : Nat := 16248703
private abbrev zcz : Nat := 1138273
private abbrev zcA : Nat := 23801
private abbrev zcB : Nat := 107791
private abbrev zcC : Nat := 42045432031
private abbrev zcD : Nat := 56277693127
private abbrev zcE : Nat := 3042943
private abbrev zcF : Nat := 10302583
private abbrev zcG : Nat := 26951
private abbrev zcH : Nat := 3452923
private abbrev zcI : Nat := 644051
private abbrev zcJ : Nat := 72728597
private abbrev zcK : Nat := 1523107
private abbrev zcL : Nat := 1173463
private abbrev zcM : Nat := 1283
private abbrev zcN : Nat := 14024671
private abbrev zcO : Nat := 778821613
private abbrev zcP : Nat := 802668511
private abbrev zcQ : Nat := 55197257
private abbrev zcR : Nat := 18187783
private abbrev zcS : Nat := 1099376361463
private abbrev zcT : Nat := 65003713
private abbrev zcU : Nat := 73785343
private abbrev zcV : Nat := 200800771
private abbrev zcW : Nat := 103058112511
private abbrev zcX : Nat := 205621428223
private abbrev zcY : Nat := 110394511
private abbrev zcZ : Nat := 2350847
private abbrev zda : Nat := 12144007
private abbrev zdb : Nat := 48689023
private abbrev zdc : Nat := 100382767
private abbrev zdd : Nat := 3523450681
private abbrev zde : Nat := 3103526911
private abbrev zdf : Nat := 600629647
private abbrev zdg : Nat := 2573533
private abbrev zdh : Nat := 6291437
private abbrev zdi : Nat := 75090503
private abbrev zdj : Nat := 5152403
private abbrev zdk : Nat := 298390879231
private abbrev zdl : Nat := 95231
private abbrev zdm : Nat := 6217736191
private abbrev zdn : Nat := 8588877823
private abbrev zdo : Nat := 200581207
private abbrev zdq : Nat := 129860113
private abbrev zdr : Nat := 3204439087
private abbrev zds : Nat := 95203
private abbrev zdt : Nat := 10321691
private abbrev zdu : Nat := 260045791
private abbrev zdv : Nat := 13267
private abbrev zdw : Nat := 97452031
private abbrev zdx : Nat := 1039917313
private abbrev zdy : Nat := 1204280347
private abbrev zdz : Nat := 8796067856383
private abbrev zdA : Nat := 2198746432261
private abbrev zdB : Nat := 18775423
private abbrev zdC : Nat := 321847
private abbrev zdD : Nat := 770047
private abbrev zdE : Nat := 28049407
private abbrev zdF : Nat := 32505793
private abbrev zdG : Nat := 28176026623
private abbrev zdH : Nat := 100278271
private abbrev zdI : Nat := 2360983423
private abbrev zdJ : Nat := 6230572927
private abbrev zdK : Nat := 549686607871
private abbrev zdL : Nat := 274842779713
private abbrev zdM : Nat := 10304807
private abbrev zdN : Nat := 1099500093463
private abbrev zdO : Nat := 5381815299967
private abbrev zdP : Nat := 3195178091263
private abbrev zdQ : Nat := 1803330781183
private abbrev zdR : Nat := 4700351
private abbrev zdS : Nat := 260046847
private abbrev zdT : Nat := 389990407
private abbrev zdU : Nat := 48576127
private abbrev zdV : Nat := 18857553691
private abbrev zdW : Nat := 9011
private abbrev zdX : Nat := 23311
private abbrev zdY : Nat := 655267
private abbrev zdZ : Nat := 16252801
private abbrev zea : Nat := 28049341
private abbrev zeb : Nat := 200777791
private abbrev zec : Nat := 6232735741
private abbrev zed : Nat := 14093802727
private abbrev zee : Nat := 1724927
private abbrev zef : Nat := 6899663
private abbrev zeg : Nat := 6408105007
private abbrev zeh : Nat := 9187
private abbrev zei : Nat := 1169683
private abbrev zej : Nat := 55246783
private abbrev zek : Nat := 100663097
private abbrev zel : Nat := 201326143
private abbrev zem : Nat := 97480573
private abbrev zen : Nat := 40886138431
private abbrev zeo : Nat := 49918658563
private abbrev zep : Nat := 26757943
private abbrev zeq : Nat := 14022991
private abbrev zer : Nat := 56098687
private abbrev zes : Nat := 56098303
private abbrev zeu : Nat := 387598591
private abbrev zev : Nat := 16624123903
private abbrev zew : Nat := 4457
private abbrev zex : Nat := 4705537
private abbrev zey : Nat := 97385983
private abbrev zez : Nat := 36424831
private abbrev zeA : Nat := 6090751
private abbrev zeB : Nat := 7028506591
private abbrev zeC : Nat := 220755967
private abbrev zeD : Nat := 19268485567
private abbrev zeE : Nat := 18371
private abbrev zeF : Nat := 761623
private abbrev zeG : Nat := 37604207
private abbrev zeH : Nat := 18773771
private abbrev zeI : Nat := 27620051
private abbrev zeJ : Nat := 48740287
private abbrev zeK : Nat := 6290681
private abbrev zeL : Nat := 587711
private abbrev zeM : Nat := 225110772511
private abbrev zeN : Nat := 399349268503
private abbrev zeO : Nat := 16249951
private abbrev zeP : Nat := 107037311
private abbrev zeQ : Nat := 1178596051
private abbrev zeR : Nat := 48576223
private abbrev zeS : Nat := 100335583
private abbrev zeT : Nat := 290539903
private abbrev zeU : Nat := 590282743
private abbrev zeV : Nat := 6230572903
private abbrev zeW : Nat := 25161727
private abbrev zeX : Nat := 100646911
private abbrev zeY : Nat := 328895887
private abbrev zeZ : Nat := 220789031
private abbrev zfa : Nat := 19266252883
private abbrev zfb : Nat := 25632420031
private abbrev zfc : Nat := 24373247
private abbrev zfd : Nat := 401162407
private abbrev zfe : Nat := 41274523
private abbrev zff : Nat := 146891
private abbrev zfg : Nat := 209063
private abbrev zfh : Nat := 24288013
private abbrev zfi : Nat := 97152031
private abbrev zfk : Nat := 1864153
private abbrev zfl : Nat := 112197373
private abbrev zfm : Nat := 27011
private abbrev zfn : Nat := 102680748031
private abbrev zfo : Nat := 880763647
private abbrev zfp : Nat := 56169247
private abbrev zfq : Nat := 2356911103
private abbrev zfr : Nat := 3116367871
private abbrev zfs : Nat := 9088543
private abbrev zft : Nat := 580395901
private abbrev zfu : Nat := 150157411
private abbrev zfv : Nat := 196583
private abbrev zfw : Nat := 201325001
private abbrev zfx : Nat := 150416831
private abbrev zfy : Nat := 12581357
private abbrev zfz : Nat := 150175231
private abbrev zfA : Nat := 8795010891703
private abbrev zfB : Nat := 97509343
private abbrev zfC : Nat := 1726447
private abbrev zfD : Nat := 3452893
private abbrev zfE : Nat := 431611
private abbrev zfF : Nat := 56110451
private abbrev zfG : Nat := 1197169663
private abbrev zfH : Nat := 97152511
private abbrev zfI : Nat := 13649873983
private abbrev zfJ : Nat := 24288007
private abbrev zfK : Nat := 643693
private abbrev zfL : Nat := 448784383
private abbrev zfM : Nat := 10502143
private abbrev zfN : Nat := 112197367
private abbrev zfO : Nat := 36543089503
private abbrev zfP : Nat := 3527765767
private abbrev zfQ : Nat := 97353727
private abbrev zfR : Nat := 12464390143
private abbrev zfS : Nat := 194732833
private abbrev zfT : Nat := 25667055487
private abbrev zfU : Nat := 24922291711
private abbrev zfV : Nat := 570236671
private abbrev zfW : Nat := 1572607
private abbrev zfX : Nat := 401554051
private abbrev zfY : Nat := 450223072657
private abbrev zfZ : Nat := 12465471481
private abbrev zga : Nat := 6231939247
private abbrev zgb : Nat := 13371103
private abbrev zgc : Nat := 24947720191
private abbrev zgd : Nat := 824464900087
private abbrev zge : Nat := 18840669823
private abbrev zgf : Nat := 24828213247
private abbrev zgg : Nat := 9636549631
private abbrev zgh : Nat := 775783171
private abbrev zgi : Nat := 4805623807
private abbrev zgj : Nat := 13796863
private abbrev zgk : Nat := 2580653
private abbrev zgl : Nat := 1757114431
private abbrev zgm : Nat := 220789021
private abbrev zgn : Nat := 47491
private abbrev zgo : Nat := 278503
private abbrev zgp : Nat := 164877311
private abbrev zgq : Nat := 82438591
private abbrev zgr : Nat := 3516953287
private abbrev zgs : Nat := 224402011
private abbrev zgt : Nat := 25561497862111
private abbrev zgu : Nat := 1753608617983
private abbrev zgv : Nat := 214063543
private abbrev zgw : Nat := 3535536127
private abbrev zgx : Nat := 9133850623
private abbrev zgy : Nat := 212966527
private abbrev zgz : Nat := 520029463
private abbrev zgA : Nat := 779980813
private abbrev zgB : Nat := 206116487167
private abbrev zgC : Nat := 20428241047
private abbrev zgD : Nat := 259979263
private abbrev zgE : Nat := 41023
private abbrev zgF : Nat := 6793153
private abbrev zgG : Nat := 1141979473
private abbrev zgH : Nat := 4463
private abbrev zgI : Nat := 25677455623
private abbrev zgJ : Nat := 440973781
private abbrev zgK : Nat := 1719763
private abbrev zgL : Nat := 2324907007
private abbrev zgM : Nat := 295087333
private abbrev zgN : Nat := 199378333663
private abbrev zgO : Nat := 850900033
private abbrev zgP : Nat := 99723771871
private abbrev zgQ : Nat := 1276078723
private abbrev zgR : Nat := 638040847
private abbrev zgS : Nat := 25685392351
private abbrev zgT : Nat := 12473836303
private abbrev zgU : Nat := 9427590463
private abbrev zgV : Nat := 12712020936673
private abbrev zgW : Nat := 206114652481
private abbrev zgX : Nat := 99812385823
private abbrev zgY : Nat := 12851249407
private abbrev zgZ : Nat := 102529240063
private abbrev zha : Nat := 24828215263
private abbrev zhb : Nat := 41176543
private abbrev zhc : Nat := 389916671
private abbrev zhd : Nat := 24369727
private abbrev zhe : Nat := 293983
private abbrev zhf : Nat := 779943551
private abbrev zhg : Nat := 802324813
private abbrev zhh : Nat := 329754241
private abbrev zhi : Nat := 70359885832351
private abbrev zhj : Nat := 25561424730103
private abbrev zhk : Nat := 1800886180087
private abbrev zhl : Nat := 1318920703
private abbrev zhm : Nat := 26620051
private abbrev zhn : Nat := 300822503
private abbrev zho : Nat := 1672457
private abbrev zhp : Nat := 401096887
private abbrev zhq : Nat := 77004334591
private abbrev zhr : Nat := 162945635233
private abbrev zhs : Nat := 102680656423
private abbrev zht : Nat := 150860429527

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb2 : Safe (S [991,751,3,107] 31) :=
  (B [991,751,3,107] 31 (C (L [ze,991,751,3,107] 44) (C (L [zai,991,751,107] 42) (C (B [zcM,991,751] 33 (C (L [ze,zcM,991,751] 46) (C (B [zaE,zcM,991] 36 (C (L [ze,zaE,zcM,991] 49) (C (B [zy,zaE,zcM] 39 (C (B [ze,zy,zaE,zcM] 52 (C (L [zb,ze,zy,zaE,zcM] 69) (C (L [zi,zy,zaE,zcM] 57) Z))) Z)) Z))) (C (L [zy,zcM,751] 36) Z)))) (C (L [zaE,991,3,107] 34) (C (L [zdW,991,107] 33) (C (L [zy,751,3,107] 34) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb1 : Safe (S [751,3,31,107] 26) :=
  (B [751,3,31,107] 26 (C hb2 (C (L [zr,751,3,107] 33) (C (L [zcM,751,31] 28) (C (L [zaF,751,107] 30) Z)))))
#print axioms hb1
end DirectForest
