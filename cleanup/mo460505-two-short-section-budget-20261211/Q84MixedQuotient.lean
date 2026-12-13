import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

namespace MO460505.Q84MixedQuotient

-- Exact finite quotient calculation; the projective normalization and
-- translation-model application are separate mathematical arguments.
def digit (n i : Nat) : Nat := (n / 3^i) % 3

def points : List Nat :=
  (List.range 81).filter fun n =>
    (((List.range 4).map (digit n)).find? (fun x => x != 0)) == some 1

def dot (a b : Nat) : Nat :=
  ((List.range 4).foldl (fun s i => s + digit a i * digit b i) 0) % 3

def hyperMask (a : Nat) : Nat :=
  (List.range 40).foldl
    (fun m i => if dot a (points[i]!) = 0 then m + 2^i else m) 0

structure Inputs where
  dirs : List Nat
  inside : List Nat
  normal : Nat
  rest : List Nat
  deriving DecidableEq

def inputs (rank : Nat) : Inputs :=
  let ds := [1, 3, if rank = 3 then 4 else 9]
  let n := 3^(rank-1)
  let c := points.filter (fun p => !(ds.contains p))
  { dirs := ds.map hyperMask,
    inside := (c.filter (fun p => p < n)).map hyperMask,
    normal := hyperMask n,
    rest := (c.filter (fun p => p != n)).map hyperMask }

def data3 : Inputs :=
  { dirs := [148462937170, 75305345585, 587408486680],
    inside := [294778120340],
    normal := 2013519887,
    rest := [294778120340, 893730732546, 446865370369, 224439445128, 112219726660, 56109867426, 575730118849, 288871819368, 692111094820, 8191, 950932603986, 438963405361, 219481706776, 73237956756, 66697822223, 12505848322, 557015239937, 311856531080, 706690581316, 139294146978, 103935774913, 567368026216, 317972714532, 116081746, 585242870321, 292621439256, 731495549076, 1030800277519, 193275058690, 95631019265, 563215648392, 280601314116, 904107606434, 419845738689, 243271780456, 89427825700] }

def data4 : Inputs :=
  { dirs := [148462937170, 75305345585, 2013519887],
    inside := [587408486680, 294778120340, 893730732546, 446865370369, 224439445128, 112219726660, 56109867426, 575730118849, 288871819368, 692111094820],
    normal := 8191,
    rest := [587408486680, 294778120340, 893730732546, 446865370369, 224439445128, 112219726660, 56109867426, 575730118849, 288871819368, 692111094820, 950932603986, 438963405361, 219481706776, 73237956756, 66697822223, 12505848322, 557015239937, 311856531080, 706690581316, 139294146978, 103935774913, 567368026216, 317972714532, 116081746, 585242870321, 292621439256, 731495549076, 1030800277519, 193275058690, 95631019265, 563215648392, 280601314116, 904107606434, 419845738689, 243271780456, 89427825700] }

theorem data3_exact : inputs 3 = data3 := by decide
theorem data4_exact : inputs 4 = data4 := by decide

def pop40 (x : Nat) : Nat :=
  ((List.range 40).filter fun i => x.testBit i).length

def reject (d : Inputs) (centre : Bool) (u : Nat) : Bool :=
  let sl := pop40 u
  let centreOK := if centre then sl == 24 else sl == 15 || sl == 21
  !(centreOK &&
    (3 * pop40 (Nat.land u (d.dirs[0]!)) + 60 == 54 + sl) &&
    (3 * pop40 (Nat.land u (d.dirs[1]!)) + 60 == 54 + sl) &&
    (3 * pop40 (Nat.land u (d.dirs[2]!)) + 60 == 72 + sl))

-- Include/exclude recursion over every distinct subset of the specified size.
def allXor (f : Nat → Bool) : List Nat → Nat → Nat → Bool
  | [], 0, x => f x
  | [], _+1, _ => true
  | _::_, 0, x => f x
  | b::bs, k+1, x =>
      allXor f bs k (Nat.xor x b) && allXor f bs (k+1) x

def checkCase (d : Inputs) (centre : Bool) (k : Nat) : Bool :=
  let base := d.dirs.foldl Nat.xor (if centre then 2^40-1 else 0)
  allXor (reject d centre) d.inside k base &&
    (k == 0 || allXor (reject d centre) d.rest (k-1) (Nat.xor base d.normal))

def checkRank (d : Inputs) : Bool :=
  [0,2,4].all (checkCase d false) && [1,3].all (checkCase d true)

theorem rank3_certificate : checkRank data3 = true := by decide
theorem rank4_certificate : checkRank data4 = true := by decide

end MO460505.Q84MixedQuotient

#print axioms MO460505.Q84MixedQuotient.data3_exact
#print axioms MO460505.Q84MixedQuotient.data4_exact
#print axioms MO460505.Q84MixedQuotient.rank3_certificate
#print axioms MO460505.Q84MixedQuotient.rank4_certificate
