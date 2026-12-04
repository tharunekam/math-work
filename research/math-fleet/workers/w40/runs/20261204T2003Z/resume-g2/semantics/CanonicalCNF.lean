import Std.Sat.CNF
namespace W40Coloring
abbrev Point := Fin 16
end W40Coloring
namespace W40Atoms

abbrev Point := Fin 16
abbrev Atom := (Point × Point × Point) ⊕ (Fin 12 × Point × Point)

def point (n : Nat) : Point := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
def tag (n : Nat) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def encode : Atom → Nat
  | .inl (a, b, c) => a.val * 256 + b.val * 16 + c.val
  | .inr (k, a, b) => 4096 + k.val * 256 + a.val * 16 + b.val

end W40Atoms
namespace W40Rules

open W40Coloring W40Atoms

abbrev Unit := (W40Coloring.Point × W40Coloring.Point × W40Coloring.Point) × Bool
abbrev AtomClause := List (Atom × Bool)

def color (a b c : W40Coloring.Point) : Atom := .inl (a, b, c)
def auxiliary (tag : Fin 12) (a b : W40Coloring.Point) : Atom := .inr (tag, a, b)

def fixedUnits : List Unit :=
  [((6, 7, 8), false), ((7, 8, 9), false),
   ((5, 6, 7), true), ((8, 9, 10), true)]

inductive Rule where
  | packet (a b c d : W40Coloring.Point) (slot : Fin 4) (bit : Bool)
  | noTrue5 (a b c d e : W40Coloring.Point)
  | noFalse6 (a b c d e f : W40Coloring.Point)
  | end3True (a x b : W40Coloring.Point)
  | end4True (a x y b : W40Coloring.Point)
  | end4False (a x y b : W40Coloring.Point)
  | end5False (a u v w b : W40Coloring.Point)
  | joined44 (a b : W40Coloring.Point)
  | joined35 (a b : W40Coloring.Point)
  | unit (a b c : W40Coloring.Point) (bit : Bool)
  deriving DecidableEq

/- Slots enumerate the increasing triples 012, 013, 023, 123 of a packet. -/
def packetTriple (a b c d : W40Coloring.Point) (slot : Fin 4) : Atom × Atom × Atom :=
  match slot.val with
  | 0 => (color a b c, color a b d, color a c d)
  | 1 => (color a b c, color a b d, color b c d)
  | 2 => (color a b c, color a c d, color b c d)
  | _ => (color a b d, color a c d, color b c d)

def Rule.clause : Rule → AtomClause
  | .packet a b c d slot bit =>
      let t := packetTriple a b c d slot
      [(t.1, !bit), (t.2.1, bit), (t.2.2, !bit)]
  | .noTrue5 a b c d e =>
      [(color a b c, false), (color b c d, false), (color c d e, false)]
  | .noFalse6 a b c d e f =>
      [(color a b c, true), (color b c d, true),
       (color c d e, true), (color d e f, true)]
  | .end3True a x b =>
      [(color a x b, false), (auxiliary 1 a b, true)]
  | .end4True a x y b =>
      [(color a x y, false), (color x y b, false), (auxiliary 3 a b, true)]
  | .end4False a x y b =>
      [(color a x y, true), (color x y b, true), (auxiliary 2 a b, true)]
  | .end5False a u v w b =>
      [(color a u v, true), (color u v w, true),
       (color v w b, true), (auxiliary 4 a b, true)]
  | .joined44 a b => [(auxiliary 3 a b, false), (auxiliary 2 a b, false)]
  | .joined35 a b => [(auxiliary 1 a b, false), (auxiliary 4 a b, false)]
  | .unit a b c bit => [(color a b c, bit)]

def Rule.Valid (units : List Unit) : Rule → Prop
  | .packet a b c d _ _ => a < b ∧ b < c ∧ c < d
  | .noTrue5 a b c d e => a < b ∧ b < c ∧ c < d ∧ d < e
  | .noFalse6 a b c d e f => a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f
  | .end3True a x b => a < x ∧ x < b
  | .end4True a x y b => a < x ∧ x < y ∧ y < b
  | .end4False a x y b => a < x ∧ x < y ∧ y < b
  | .end5False a u v w b => a < u ∧ u < v ∧ v < w ∧ w < b
  | .joined44 a b => a < b
  | .joined35 a b => a < b
  | .unit a b c bit => ((a, b, c), bit) ∈ units

instance instDecidableValid (units : List Unit) (r : Rule) : Decidable (Rule.Valid units r) := by
  cases r <;> dsimp [Rule.Valid] <;> infer_instance

end W40Rules
namespace W40Dense

open W40Atoms

/-- The zero-based DIMACS variable order, with orientation atoms followed by four auxiliary tags per pair. -/
def forwardTable : Array Nat := #[
  18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36,
  37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 52, 53, 54, 55, 56,
  57, 58, 59, 60, 61, 62, 63, 69, 70, 71, 72, 73, 74, 75, 76, 77,
  78, 79, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 103, 104, 105, 106,
  107, 108, 109, 110, 111, 120, 121, 122, 123, 124, 125, 126, 127, 137, 138, 139,
  140, 141, 142, 143, 154, 155, 156, 157, 158, 159, 171, 172, 173, 174, 175, 188,
  189, 190, 191, 205, 206, 207, 222, 223, 239, 291, 292, 293, 294, 295, 296, 297,
  298, 299, 300, 301, 302, 303, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317,
  318, 319, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 342, 343, 344,
  345, 346, 347, 348, 349, 350, 351, 359, 360, 361, 362, 363, 364, 365, 366, 367,
  376, 377, 378, 379, 380, 381, 382, 383, 393, 394, 395, 396, 397, 398, 399, 410,
  411, 412, 413, 414, 415, 427, 428, 429, 430, 431, 444, 445, 446, 447, 461, 462,
  463, 478, 479, 495, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575,
  581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 598, 599, 600, 601, 602,
  603, 604, 605, 606, 607, 615, 616, 617, 618, 619, 620, 621, 622, 623, 632, 633,
  634, 635, 636, 637, 638, 639, 649, 650, 651, 652, 653, 654, 655, 666, 667, 668,
  669, 670, 671, 683, 684, 685, 686, 687, 700, 701, 702, 703, 717, 718, 719, 734,
  735, 751, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 854, 855, 856,
  857, 858, 859, 860, 861, 862, 863, 871, 872, 873, 874, 875, 876, 877, 878, 879,
  888, 889, 890, 891, 892, 893, 894, 895, 905, 906, 907, 908, 909, 910, 911, 922,
  923, 924, 925, 926, 927, 939, 940, 941, 942, 943, 956, 957, 958, 959, 973, 974,
  975, 990, 991, 1007, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1127, 1128,
  1129, 1130, 1131, 1132, 1133, 1134, 1135, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1161,
  1162, 1163, 1164, 1165, 1166, 1167, 1178, 1179, 1180, 1181, 1182, 1183, 1195, 1196, 1197, 1198,
  1199, 1212, 1213, 1214, 1215, 1229, 1230, 1231, 1246, 1247, 1263, 1383, 1384, 1385, 1386, 1387,
  1388, 1389, 1390, 1391, 1400, 1401, 1402, 1403, 1404, 1405, 1406, 1407, 1417, 1418, 1419, 1420,
  1421, 1422, 1423, 1434, 1435, 1436, 1437, 1438, 1439, 1451, 1452, 1453, 1454, 1455, 1468, 1469,
  1470, 1471, 1485, 1486, 1487, 1502, 1503, 1519, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663,
  1673, 1674, 1675, 1676, 1677, 1678, 1679, 1690, 1691, 1692, 1693, 1694, 1695, 1707, 1708, 1709,
  1710, 1711, 1724, 1725, 1726, 1727, 1741, 1742, 1743, 1758, 1759, 1775, 1929, 1930, 1931, 1932,
  1933, 1934, 1935, 1946, 1947, 1948, 1949, 1950, 1951, 1963, 1964, 1965, 1966, 1967, 1980, 1981,
  1982, 1983, 1997, 1998, 1999, 2014, 2015, 2031, 2202, 2203, 2204, 2205, 2206, 2207, 2219, 2220,
  2221, 2222, 2223, 2236, 2237, 2238, 2239, 2253, 2254, 2255, 2270, 2271, 2287, 2475, 2476, 2477,
  2478, 2479, 2492, 2493, 2494, 2495, 2509, 2510, 2511, 2526, 2527, 2543, 2748, 2749, 2750, 2751,
  2765, 2766, 2767, 2782, 2783, 2799, 3021, 3022, 3023, 3038, 3039, 3055, 3294, 3295, 3311, 3567,
  4865, 4609, 4353, 5121, 4866, 4610, 4354, 5122, 4867, 4611, 4355, 5123, 4868, 4612, 4356, 5124,
  4869, 4613, 4357, 5125, 4870, 4614, 4358, 5126, 4871, 4615, 4359, 5127, 4872, 4616, 4360, 5128,
  4873, 4617, 4361, 5129, 4874, 4618, 4362, 5130, 4875, 4619, 4363, 5131, 4876, 4620, 4364, 5132,
  4877, 4621, 4365, 5133, 4878, 4622, 4366, 5134, 4879, 4623, 4367, 5135, 4882, 4626, 4370, 5138,
  4883, 4627, 4371, 5139, 4884, 4628, 4372, 5140, 4885, 4629, 4373, 5141, 4886, 4630, 4374, 5142,
  4887, 4631, 4375, 5143, 4888, 4632, 4376, 5144, 4889, 4633, 4377, 5145, 4890, 4634, 4378, 5146,
  4891, 4635, 4379, 5147, 4892, 4636, 4380, 5148, 4893, 4637, 4381, 5149, 4894, 4638, 4382, 5150,
  4895, 4639, 4383, 5151, 4899, 4643, 4387, 5155, 4900, 4644, 4388, 5156, 4901, 4645, 4389, 5157,
  4902, 4646, 4390, 5158, 4903, 4647, 4391, 5159, 4904, 4648, 4392, 5160, 4905, 4649, 4393, 5161,
  4906, 4650, 4394, 5162, 4907, 4651, 4395, 5163, 4908, 4652, 4396, 5164, 4909, 4653, 4397, 5165,
  4910, 4654, 4398, 5166, 4911, 4655, 4399, 5167, 4916, 4660, 4404, 5172, 4917, 4661, 4405, 5173,
  4918, 4662, 4406, 5174, 4919, 4663, 4407, 5175, 4920, 4664, 4408, 5176, 4921, 4665, 4409, 5177,
  4922, 4666, 4410, 5178, 4923, 4667, 4411, 5179, 4924, 4668, 4412, 5180, 4925, 4669, 4413, 5181,
  4926, 4670, 4414, 5182, 4927, 4671, 4415, 5183, 4933, 4677, 4421, 5189, 4934, 4678, 4422, 5190,
  4935, 4679, 4423, 5191, 4936, 4680, 4424, 5192, 4937, 4681, 4425, 5193, 4938, 4682, 4426, 5194,
  4939, 4683, 4427, 5195, 4940, 4684, 4428, 5196, 4941, 4685, 4429, 5197, 4942, 4686, 4430, 5198,
  4943, 4687, 4431, 5199, 4950, 4694, 4438, 5206, 4951, 4695, 4439, 5207, 4952, 4696, 4440, 5208,
  4953, 4697, 4441, 5209, 4954, 4698, 4442, 5210, 4955, 4699, 4443, 5211, 4956, 4700, 4444, 5212,
  4957, 4701, 4445, 5213, 4958, 4702, 4446, 5214, 4959, 4703, 4447, 5215, 4967, 4711, 4455, 5223,
  4968, 4712, 4456, 5224, 4969, 4713, 4457, 5225, 4970, 4714, 4458, 5226, 4971, 4715, 4459, 5227,
  4972, 4716, 4460, 5228, 4973, 4717, 4461, 5229, 4974, 4718, 4462, 5230, 4975, 4719, 4463, 5231,
  4984, 4728, 4472, 5240, 4985, 4729, 4473, 5241, 4986, 4730, 4474, 5242, 4987, 4731, 4475, 5243,
  4988, 4732, 4476, 5244, 4989, 4733, 4477, 5245, 4990, 4734, 4478, 5246, 4991, 4735, 4479, 5247,
  5001, 4745, 4489, 5257, 5002, 4746, 4490, 5258, 5003, 4747, 4491, 5259, 5004, 4748, 4492, 5260,
  5005, 4749, 4493, 5261, 5006, 4750, 4494, 5262, 5007, 4751, 4495, 5263, 5018, 4762, 4506, 5274,
  5019, 4763, 4507, 5275, 5020, 4764, 4508, 5276, 5021, 4765, 4509, 5277, 5022, 4766, 4510, 5278,
  5023, 4767, 4511, 5279, 5035, 4779, 4523, 5291, 5036, 4780, 4524, 5292, 5037, 4781, 4525, 5293,
  5038, 4782, 4526, 5294, 5039, 4783, 4527, 5295, 5052, 4796, 4540, 5308, 5053, 4797, 4541, 5309,
  5054, 4798, 4542, 5310, 5055, 4799, 4543, 5311, 5069, 4813, 4557, 5325, 5070, 4814, 4558, 5326,
  5071, 4815, 4559, 5327, 5086, 4830, 4574, 5342, 5087, 4831, 4575, 5343, 5103, 4847, 4591, 5359]

def forward (i : Nat) : Nat := forwardTable[i]?.getD 0

def tripleRank (a b c : Point) : Nat :=
  (560 - (16 - a.val) * (15 - a.val) * (14 - a.val) / 6) +
  ((15 - a.val) * (14 - a.val) / 2 - (16 - b.val) * (15 - b.val) / 2) +
  (c.val - b.val - 1)

def pairRank (a b : Point) : Nat :=
  a.val * (31 - a.val) / 2 + (b.val - a.val - 1)

def denseIndex : Atom → Nat
  | .inl (a, b, c) => tripleRank a b c
  | .inr (k, a, b) =>
    560 + 4 * pairRank a b +
      (match k.val with | 3 => 0 | 2 => 1 | 1 => 2 | 4 => 3 | _ => 0)

def supported : Atom → Prop
  | .inl (a, b, c) => a < b ∧ b < c
  | .inr (k, a, b) => a < b ∧ (k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4)

instance (a : Atom) : Decidable (supported a) := by
  rcases a with ⟨a, b, c⟩ | ⟨k, a, b⟩ <;> unfold supported <;> infer_instance

end W40Dense
namespace W40Bridge

open W40Rules W40Dense W40Atoms W40Coloring

def denseClause (r : Rule) : Std.Sat.CNF.Clause Nat :=
  r.clause.map fun l => (denseIndex l.1, l.2)

def admissible (units : List W40Rules.Unit) (r : Rule) : Bool :=
  decide (r.Valid units) && r.clause.all fun l => decide (supported l.1) && (forward (denseIndex l.1) == encode l.1)

def denseCNF (units : List W40Rules.Unit) (rules : List Rule) : Std.Sat.CNF Nat :=
  ⟨((rules.filter (admissible units)).map denseClause).toArray⟩

end W40Bridge
namespace W40Cases

open W40Rules W40Bridge W40Coloring

def choose : Nat → List W40Coloring.Point → List (List W40Coloring.Point)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: as => (choose k as).map (a :: ·) ++ choose (k+1) as

def points : List W40Coloring.Point := List.finRange 16

def packetRules : List Rule := (choose 4 points).flatMap fun xs =>
  match xs with
  | [a,b,c,d] => (List.finRange 4).flatMap fun i =>
      [.packet a b c d i false, .packet a b c d i true]
  | _ => []

def forbiddenRules : List Rule :=
  ((choose 5 points).filterMap fun xs => match xs with
    | [a,b,c,d,e] => some (.noTrue5 a b c d e : Rule)
    | _ => none) ++
  ((choose 6 points).filterMap fun xs => match xs with
    | [a,b,c,d,e,f] => some (.noFalse6 a b c d e f : Rule)
    | _ => none)

def pairRules (a b : W40Coloring.Point) : List Rule :=
  let inside := points.filter fun x => decide (a < x ∧ x < b)
  [.joined44 a b, .joined35 a b] ++
  ((choose 2 inside).flatMap fun xs => match xs with
    | [x,y] => [.end4True a x y b, .end4False a x y b]
    | _ => []) ++
  (inside.map fun x => .end3True a x b) ++
  ((choose 3 inside).filterMap fun xs => match xs with
    | [u,v,w] => some (.end5False a u v w b)
    | _ => none)

def baseRules : List Rule := packetRules ++ forbiddenRules ++
  ((choose 2 points).flatMap fun xs => match xs with
    | [a,b] => pairRules a b
    | _ => [])

def unitsFor (first second : Bool) : List W40Rules.Unit :=
  fixedUnits ++ [((12,13,14),first), (if first then (10,11,12) else (6,9,11),second)]

def rulesFor (first second : Bool) : List Rule := baseRules ++
  (unitsFor first second).map fun ((a,b,c),v) => .unit a b c v

def caseCNF (first second : Bool) : Std.Sat.CNF Nat :=
  denseCNF (unitsFor first second) (rulesFor first second)

end W40Cases
