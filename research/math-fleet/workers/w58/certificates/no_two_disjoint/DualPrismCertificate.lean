import Mathlib

/-! Finite two-layer incidence certificate for the normalized five-cube:
the lower empty square moves in axes 0,1 and the upper one in axes 2,3.
Each four-dimensional horizontal layer is encoded relative to its marked
square and a common moving axis. The finite theorem uses only these relative
encodings, empty-face incidence, and parity of the individual three-prisms.
The transfer from a cube graph to these incidence hypotheses is separate. -/

namespace MathFleet.W58.DualPrismCertificate

/-- Bit position zero corresponds to the head of the list. -/
def bits (l : List Bool) : Nat :=
  l.foldr (fun b rest => 2 * rest + if b then 1 else 0) 0

def dualPairs : List (Nat × Nat) :=
  (List.range 8).flatMap fun u =>
    ((List.range 8).filter fun v => decide (u < v ∧ u / 2 ≠ v / 2)).map fun v => (u,v)

def baseEdges : List (Nat × Nat) :=
  (List.range 16).flatMap fun x =>
    ((List.range 4).filter fun i => !(x.testBit i)).map fun i => (x,i)

def fixedAt (x u : Nat) : Bool := x.testBit (u/2) == (u%2 == 1)

def meets (u : Nat) (t : Nat × Nat) : Bool := (u == t.1) || (u == t.2)
def movesIn (i : Nat) (t : Nat × Nat) : Bool :=
  (i != t.1/2) && (i != t.2/2)

private def starMasks : List Nat := [63, 4032, 61505, 983170, 3215620, 12722696, 5522448, 11044896]
private def cornerMasks : List Nat := [1069077, 1070400, 1376278, 1377664, 4218905, 4220480, 4587546, 4589184, 2134053, 2136384, 2687014, 2689408, 8429609, 8432192, 9044010, 9046656]
private def deniedMasks : List Nat := [63, 3, 12, 48, 4032, 192, 768, 3072,
   65, 61505, 12288, 49152, 130, 983170, 196608, 786432,
   260, 69632, 3215620, 3145728, 520, 139264, 12722696, 12582912,
   1040, 278528, 5242880, 5522448, 2080, 557056, 10485760, 11044896]
private def boundaryMasks : List Nat := [4210700, 67371776, 2097674, 537157632, 8454, 610271232,
   16842848, 134745088, 8390736, 1074364416, 33840, 1233125376,
   1048649, 268521472, 4133, 290455552, 33557120, 2148401152,
   132480, 2382364672, 147, 45088768, 176128, 4026531840]
private def edgeTests : List (Nat × Nat × Nat) :=
  [(0, 1, 16843008), (0, 2, 33685506), (0, 4, 67109892), (0, 8, 526344),
   (1, 3, 33685536), (1, 5, 67109952), (1, 9, 526464), (2, 3, 16846848),
   (2, 6, 67125252), (2, 10, 557064), (3, 7, 67125312), (3, 11, 557184),
   (4, 5, 17826048), (4, 6, 35651586), (4, 12, 8390664), (5, 7, 35651616),
   (5, 13, 8390784), (6, 7, 17829888), (6, 14, 8421384), (7, 15, 8421504),
   (8, 9, 268501248), (8, 10, 537001986), (8, 12, 1073742852), (9, 11, 537002016),
   (9, 13, 1073742912), (10, 11, 268505088), (10, 14, 1073758212), (11, 15, 1073758272),
   (12, 13, 269484288), (12, 14, 538968066), (13, 15, 538968096), (14, 15, 269488128)]

theorem star_masks_geometry :
    starMasks = (List.range 8).map (fun u => bits (dualPairs.map (meets u))) := by
  decide +kernel

theorem corner_masks_geometry :
    cornerMasks = (List.range 16).map (fun x =>
      bits (dualPairs.map fun t => fixedAt x t.1 && fixedAt x t.2)) := by
  decide +kernel

theorem denied_masks_geometry :
    deniedMasks = (List.range 8).flatMap (fun u => (List.range 4).map fun i =>
      bits (dualPairs.map fun t => meets u t && !(movesIn i t))) := by
  decide +kernel

theorem boundary_masks_geometry :
    boundaryMasks = dualPairs.map (fun t => bits (baseEdges.map fun e =>
      fixedAt e.1 t.1 && fixedAt e.1 t.2 && movesIn e.2 t)) := by
  decide +kernel

theorem edge_tests_geometry :
    edgeTests = baseEdges.map (fun e =>
      (e.1, e.1 + 2^e.2, bits ((List.range 8).flatMap (fun u => (List.range 4).map fun i =>
        (i == e.2) && (u / 2 != e.2) && fixedAt e.1 u)))) := by
  decide +kernel

def dropBit (s : Nat) : Nat := s &&& (s-1)
def atMostOne (s : Nat) : Bool := dropBit s == 0
def atMostTwo (s : Nat) : Bool := atMostOne (dropBit s)
def zeroOrTwo (s : Nat) : Bool :=
  (s == 0) || (!(atMostOne s) && atMostTwo s)

/-- Each dual vertex has degree zero or two. Each cube corner lies in at
most two chosen squares. Masks are low-bit-first, in `dualPairs` order. -/
def admissible (a : Nat) : Bool :=
  starMasks.all (fun t => zeroOrTwo (a &&& t)) &&
    cornerMasks.all (fun t => atMostTwo (a &&& t))

structure Profile where
  faces : Nat
  sides : Nat
  rungs : Nat
  deriving DecidableEq

/-- A side bit permits the named common moving axis; a rung bit permits a
mixed empty square based at that edge, using this layer's tests alone. -/
def profile (a : Nat) : Profile :=
  let sides := bits (deniedMasks.map fun d => (a &&& d) == 0)
  let avail := bits (cornerMasks.map fun c => atMostOne (a &&& c))
  let rungs := bits (edgeTests.map fun e =>
    (avail.testBit e.1) && (avail.testBit e.2.1) && ((sides &&& e.2.2) == e.2.2))
  ⟨a, sides, rungs⟩

/-- The row's marked face is followed by the 11 other dual edges in the
three remaining signed-coordinate parts. Raw bits use exactly that order. -/
private def encodingRows : List (Nat × List Nat) :=
  [(20, [12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23]),
   (20, [2, 3, 4, 5, 8, 9, 10, 11, 21, 22, 23]),
   (0, [1, 4, 5, 6, 7, 10, 11, 14, 15, 18, 19]),
   (0, [1, 2, 3, 6, 7, 8, 9, 12, 13, 16, 17])]

private def encodingBase (mark omittedAxis : Nat) : Nat × List Nat :=
  (mark, (List.range dualPairs.length).filter fun k =>
    let t := dualPairs[k]!
    k != mark && (t.1/2 != omittedAxis) && (t.2/2 != omittedAxis))

theorem encoding_rows_geometry :
    encodingRows = [encodingBase 20 0, encodingBase 20 1,
      encodingBase 0 2, encodingBase 0 3] ∧
    dualPairs[20]! = (4,6) ∧ dualPairs[0]! = (0,2) := by
  decide +kernel

def decode (lower omittedAxis : Bool) (raw : Nat) : Nat :=
  let k : Nat := (if lower then 0 else 2) + (if omittedAxis then 1 else 0)
  let t := encodingRows[k]!
  t.2.zipIdx.foldl (fun m e => if raw.testBit e.2 then m ||| (1 <<< e.1) else m) (1 <<< t.1)

private def low : List Profile := [⟨1049368, 4070768546, 1621721088⟩, ⟨1050124, 4070768426, 1621385216⟩,
   ⟨1050928, 1660092198, 1684054016⟩, ⟨1051684, 1660092258, 1770037248⟩,
   ⟨1269760, 4052849151, 2451439616⟩, ⟨1454080, 4052818431, 2450608128⟩,
   ⟨1687552, 1374754303, 2438074368⟩, ⟨1871872, 1374769663, 2650935296⟩,
   ⟨3145776, 586416118, 1619632144⟩, ⟨3147304, 581173026, 1082138626⟩,
   ⟨3148312, 581173026, 539000848⟩, ⟨3148800, 586415983, 1613029378⟩,
   ⟨3194880, 301200895, 2450395264⟩, ⟨3579904, 294851071, 2181042177⟩,
   ⟨3825664, 294851071, 269615232⟩, ⟨3932160, 301162495, 2417184769⟩,
   ⟨5242892, 4079157242, 1772126224⟩, ⟨5243648, 4079157167, 1692409858⟩,
   ⟨5245224, 1663237922, 1075871746⟩, ⟨5245476, 1663237922, 545267728⟩,
   ⟨5255168, 4078041599, 2651979904⟩, ⟨5439488, 4078018559, 2471497729⟩,
   ⟨5873664, 1393627647, 2148663297⟩, ⟨5935104, 1393627647, 301994112⟩,
   ⟨7340072, 589561842, 1082163347⟩, ⟨7342592, 589561647, 538976403⟩,
   ⟨7380992, 320074239, 2181169299⟩, ⟨7995392, 320020479, 269488275⟩,
   ⟨9438000, 572719014, 10526720⟩, ⟨9438756, 572718882, 8396800⟩,
   ⟨9439512, 572718882, 2129920⟩, ⟨9440268, 572718954, 10526720⟩,
   ⟨9682944, 286365183, 34738176⟩, ⟨9867264, 286331391, 33558528⟩,
   ⟨10051584, 286331391, 1179648⟩, ⟨10235904, 286349823, 34738176⟩,
   ⟨11534360, 841220082, 1118863376⟩, ⟨11535872, 841219887, 581967874⟩,
   ⟨11558912, 823390719, 2192703616⟩, ⟨11927552, 823336959, 313528321⟩,
   ⟨13631524, 590544882, 1082306576⟩, ⟨13633792, 590544687, 539144194⟩,
   ⟨13668352, 322040319, 2181214336⟩, ⟨14221312, 321986559, 269660161⟩,
   ⟨15728640, 859045887, 4071796883⟩]
private def high : List Profile := [⟨195, 4294954188, 223170412⟩, ⟨325, 4294638728, 2148485632⟩,
   ⟨585, 4289723528, 34343624⟩, ⟨1105, 4143971396, 2403337472⟩,
   ⟨2145, 1879047236, 201459108⟩, ⟨4483, 4294494348, 67977984⟩,
   ⟨4873, 4289263784, 1074629120⟩, ⟨8835, 4287613068, 67373896⟩,
   ⟨8965, 4287297704, 9177680⟩, ⟨17539, 4110402636, 222561024⟩,
   ⟨19489, 1694495844, 1300235520⟩, ⟨34947, 1342161996, 67372836⟩,
   ⟨35857, 1191179364, 201360688⟩, ⟨65733, 4294479048, 17645664⟩,
   ⟨65859, 4294478988, 5062668⟩, ⟨69635, 4294543612, 1074645056⟩,
   ⟨70281, 4289300616, 328256⟩, ⟨74373, 4287137928, 262208⟩,
   ⟨74499, 4287137964, 786504⟩, ⟨131273, 4287597768, 16845416⟩,
   ⟨131651, 4287597708, 4213324⟩, ⟨135561, 4287137928, 66048⟩,
   ⟨135939, 4287137964, 84480⟩, ⟨139267, 4288645372, 8981080⟩,
   ⟨139653, 4288317576, 328256⟩, ⟨196937, 4287143048, 590344⟩,
   ⟨197189, 4287143048, 280640⟩, ⟨200713, 4287207672, 34147008⟩,
   ⟨204805, 4288190712, 2148468800⟩, ⟨262353, 4110372036, 222363744⟩,
   ⟨263235, 4110371916, 222314508⟩, ⟨278531, 4127147260, 1304429600⟩,
   ⟨280737, 1711227972, 83886368⟩, ⟨297105, 1157579844, 67108896⟩,
   ⟨297987, 1157579884, 201326628⟩, ⟨524513, 1342131396, 16844132⟩,
   ⟨526403, 1342131276, 4212012⟩, ⟨541857, 1157579844, 16777472⟩,
   ⟨543747, 1157579884, 20972800⟩, ⟨557059, 1610564860, 151029044⟩,
   ⟨558225, 1459569732, 83886368⟩, ⟨787553, 1157585988, 150995204⟩,
   ⟨788561, 1157585988, 71304224⟩, ⟨802849, 1174361332, 151127456⟩,
   ⟨819217, 1426019572, 2399142944⟩]

private def catalogue (lower : Bool) : List Profile := if lower then low else high

private def enclosed (lower omittedAxis : Bool) (raw : Nat) : Bool :=
  let a := decode lower omittedAxis raw
  !(admissible a) || (catalogue lower).any (fun t => decide (t = profile a))

/-- The two side constraints and the one-prism parity test, combined. -/
def compatible (a b : Profile) : Bool :=
  let sides := a.sides &&& b.sides
  let rungs := a.rungs &&& b.rungs
  let different := a.faces ^^^ b.faces
  (List.range 8).all (fun u => (sides &&& (15 <<< (4*u))) != 0) &&
    boundaryMasks.zipIdx.all (fun e =>
      !(different.testBit e.2) || ((e.1 &&& rungs) != 0))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem complete_table (lower omittedAxis : Bool) :
    (List.range 2048).all (enclosed lower omittedAxis) = true := by
  cases lower <;> cases omittedAxis <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pairs_checked :
    low.all (fun a => high.all (fun b => !(compatible a b))) = true := by
  decide +kernel

private theorem in_catalogue (lower omittedAxis : Bool) (raw : Fin 2048)
    (h : admissible (decode lower omittedAxis raw.val) = true) :
    profile (decode lower omittedAxis raw.val) ∈ catalogue lower := by
  have he := List.all_eq_true.mp (complete_table lower omittedAxis) raw.val
    (List.mem_range.mpr raw.isLt)
  have hyes : (catalogue lower).any
      (fun t => decide (t = profile (decode lower omittedAxis raw.val))) = true := by
    simpa only [enclosed, h, Bool.not_true, Bool.false_or] using he
  obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp hyes
  exact (of_decide_eq_true heq) ▸ ht

/-- No pair of admissible relative encodings can simultaneously satisfy the
necessary side-facet and three-prism conditions. -/
theorem incompatible_of_admissible (omitLow omitHigh : Bool) (a b : Fin 2048)
    (ha : admissible (decode true omitLow a.val) = true)
    (hb : admissible (decode false omitHigh b.val) = true) :
    compatible (profile (decode true omitLow a.val))
      (profile (decode false omitHigh b.val)) = false := by
  have hL : profile (decode true omitLow a.val) ∈ low := in_catalogue true omitLow a ha
  have hU : profile (decode false omitHigh b.val) ∈ high := in_catalogue false omitHigh b hb
  have h := List.all_eq_true.mp (List.all_eq_true.mp pairs_checked _ hL) _ hU
  simpa using h

#print axioms encoding_rows_geometry
#print axioms incompatible_of_admissible

end MathFleet.W58.DualPrismCertificate
