import AllProgramCore
import Mathlib.Tactic.Eval

/-!
# Sized certificate words for independent kernel verification

The untrusted producer below is W878's Program, with only the split-priority
tie breaker changed. Equal domain sizes prefer a smaller remaining deficit,
then reverse the order of leaf labels. All certificate semantics and proofs
remain in the original ClassifierSym and MaskSeed modules.

The payload is a numerical data word, never a proof. The low 16 header bits
are the token and the high 16 bits are the left subtree's node count.
This allows each child to decode a disjoint word without first traversing
its sibling. The intended negative trees have fewer than 65,536 nodes.
An incorrect producer cannot discharge the independent checkFrom theorem.
-/
namespace Cage70.Checker

namespace SizedProgram

private def actVert (i : ℕ) : ℕ := if i < 16 then i else i + 15
private def rowMask (n mat u : ℕ) : ℕ := (mat >>> (n * u)) % (2 ^ n)
private def setBit2 (n mat u v : ℕ) : ℕ := mat ||| (1 <<< (n * u + v))
private def bitDiff (a b : ℕ) : ℕ := a &&& (a ^^^ b)

/-- O(1) lowest-set-bit index for `0 < bits < 2^36` via mod-37 lookup table (`ord_37(2) = 36`). -/
private def ctzTable37 : ℕ :=
  0x124c850524e56218c29d3df5998d11c43612dc79840381b5c2681000

private def ctz34 (bits : ℕ) : ℕ :=
  let p := bits - (bits &&& (bits - 1))
  (ctzTable37 >>> (6 * (p % 37))) % 64

private def popLe3 (b : ℕ) : ℕ :=
  if b = 0 then 0 else
    let b1 := b &&& (b - 1)
    if b1 = 0 then 1 else
      let b2 := b1 &&& (b1 - 1)
      if b2 = 0 then 2 else 3

private def stepMask (n mat : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, bits =>
    if bits = 0 then 0
    else
      let u := ctz34 bits
      let rest := stepMask n mat fuel (bits &&& (bits - 1))
      if u < n then
        if bits.testBit u then rowMask n mat u ||| rest
        else rest
      else rest

private def distForb (n mat1 mat2 v : ℕ) : ℕ :=
  let s1 := rowMask n mat1 v
  let v0 := 1 <<< v
  let s2 := bitDiff (stepMask n mat2 n s1) v0
  let s3 := bitDiff (stepMask n mat1 n s2) s1
  let s4 := bitDiff (stepMask n mat2 n s3) (s2 ||| v0)
  let s5 := bitDiff (stepMask n mat1 n s4) (s1 ||| s3)
  let s6 := bitDiff (stepMask n mat2 n s5) (s2 ||| s4 ||| v0)
  let s7 := stepMask n mat1 n s6
  s1 ||| s3 ||| s5 ||| s7

private def buildCand (n mat2 bad : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let rest := buildCand n mat2 bad i
    let u := actVert i
    if bad.testBit u then rest
    else if popLe3 (rowMask n mat2 u) < 3 then rest ||| (1 <<< u)
    else rest

private def checkDeadSide (n mat1 mat2 forb1 v : ℕ) : Bool :=
  if v < n then
    if v < 16 ∨ 31 ≤ v then
      let rv := rowMask n mat1 v
      let dv := popLe3 rv
      let bad := rv ||| rowMask n forb1 v ||| distForb n mat1 mat2 v
      let cand := buildCand n mat2 bad (n - 15)
      let m0 := if (cand &&& 255) = 0 then 0 else 1
      let m1 := if (cand &&& 65280) = 0 then 0 else 1
      let mE := popLe3 (cand >>> 31)
      decide (dv + m0 + m1 + mE < 3)
    else false
  else false

private def checkBlockL (n adjL forbL f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjL u == (1 <<< (23 + u / 2))) &&
    (rowMask n forbL u == f0) &&
    checkBlockL n adjL forbL f0 base j

private def checkBlockP (n adjP forbP f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjP u == (1 <<< (16 + u / 2))) &&
    (rowMask n forbP u == f0) &&
    checkBlockP n adjP forbP f0 base j

private def checkSym (n adjP adjL forbP forbL p l sym : ℕ) : Bool :=
  if sym = 0 then true
  else if sym ≤ 4 then
    if l < 16 then
      let sz := 1 <<< sym
      let base := (l >>> sym) <<< sym
      checkBlockL n adjL forbL (rowMask n forbL l) base sz
    else false
  else if sym ≤ 8 then
    let s := sym - 4
    if p < 16 then
      let sz := 1 <<< s
      let base := (p >>> s) <<< s
      checkBlockP n adjP forbP (rowMask n forbP p) base sz
    else false
  else false

private def forbBlockL (n p base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockL n p base j (setBit2 n fP p u) (setBit2 n fL u p)

private def forbBlockP (n l base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockP n l base j (setBit2 n fP u l) (setBit2 n fL l u)

private def applyForbOrbit (n forbP forbL p l sym : ℕ) : ℕ × ℕ :=
  if sym = 0 then (setBit2 n forbP p l, setBit2 n forbL l p)
  else if sym ≤ 4 then
    let sz := 1 <<< sym
    let base := (l >>> sym) <<< sym
    forbBlockL n p base sz forbP forbL
  else
    let s := sym - 4
    let sz := 1 <<< s
    let base := (p >>> s) <<< s
    forbBlockP n l base sz forbP forbL


private def treeEdgesList : List (ℕ × ℕ) :=
  [(20, 26), (20, 24), (20, 25), (16, 24), (17, 24), (18, 25), (19, 25),
   (16, 16), (16, 17), (17, 18), (17, 19), (18, 20), (18, 21), (19, 22), (19, 23),
   (0, 16), (1, 16), (2, 17), (3, 17), (4, 18), (5, 18), (6, 19), (7, 19),
   (8, 20), (9, 20), (10, 21), (11, 21), (12, 22), (13, 22), (14, 23), (15, 23),
   (21, 26), (22, 26), (21, 27), (21, 28), (22, 29), (22, 30),
   (23, 27), (24, 27), (25, 28), (26, 28), (27, 29), (28, 29), (29, 30), (30, 30),
   (23, 0), (23, 1), (24, 2), (24, 3), (25, 4), (25, 5), (26, 6), (26, 7),
   (27, 8), (27, 9), (28, 10), (28, 11), (29, 12), (29, 13), (30, 14), (30, 15)]

private def addEdgeList (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], aP, aL => (aP, aL)
  | (p, l) :: rest, aP, aL => addEdgeList n rest (setBit2 n aP p l) (setBit2 n aL l p)



private def active35 : List Nat := (List.range 16) ++ [31, 32, 33, 34]

private def count20 : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, v => if v = 0 then 0 else 1 + count20 fuel (v &&& (v-1))

private def roomMask (mat : Nat) : Nat :=
  active35.foldl (fun r v => if popLe3 (rowMask 35 mat v) < 3 then r ||| (1 <<< v) else r) 0

private def selectDomain (cand deficit : Nat) : Nat × Nat :=
  let left := cand &&& 255
  let right := cand &&& 65280
  let tail := cand >>> 31
  let cap := (if left = 0 then 0 else 1) + (if right = 0 then 0 else 1) + popLe3 tail
  if cap = deficit then
    let d := if left ≠ 0 ∧ count20 20 left < count20 20 cand then left else cand
    let d := if right ≠ 0 ∧ count20 20 right < count20 20 d then right else d
    (cap, if tail = 0 then d else 1 <<< (31 + ctz34 tail))
  else (cap,cand)

private inductive Choice where
  | model
  | dead (side : Bool) (v : Nat)
  | edge (rate p l : Nat)

private def consider (side : Bool) (a b f room : Nat) (old : Choice) (v : Nat) : Choice :=
  match old with
  | .dead side' v' => .dead side' v'
  | _ =>
    let row := rowMask 35 a v
    let degree := popLe3 row
    if degree = 3 then old else
    let cand := bitDiff room (rowMask 35 f v ||| distForb 35 a b v)
    let deficit := 3 - degree
    let (cap,dom) := selectDomain cand deficit
    if cap < deficit then .dead side v else
    let rate := (if v < 31 then 1000000 else 0) + 1000 * count20 20 dom + (if v < 31 then 100 else 0) +
      128 * deficit + (if v < 16 then 15 - v else v)
    let i := ctz34 dom
    let edge := Choice.edge rate (if side then i else v) (if side then v else i)
    match old with
    | .edge oldRate _ _ => if rate < oldRate then edge else old
    | .model => edge
    | .dead side' v' => .dead side' v'

private def choose (ap al fp fl : Nat) : Choice :=
  let pRoom := roomMask ap
  let lRoom := roomMask al
  let r := active35.foldl (consider false ap al fp lRoom) .model
  active35.foldl (consider true al ap fl pRoom) r

private def blockLevel (point : Bool) (ap al fp fl p l : Nat) : Nat :=
  let codes := [4,3,2,1]
  (codes.find? (fun d => checkSym 35 ap al fp fl p l (if point then d+4 else d))).getD 0

private def chooseSym (ap al fp fl p l : Nat) : Nat :=
  let sp := blockLevel true ap al fp fl p l
  let sl := blockLevel false ap al fp fl p l
  if sp > sl then sp+4 else sl

def build (modelAt : Nat → ModelWitness) : Nat → Nat → Nat → Nat → Nat → Cert
  | 0, _, _, _, _ => .deadPoint 0
  | fuel+1, ap, al, fp, fl =>
    match choose ap al fp fl with
    | .dead side v =>
      if side then .deadLine (Fin.ofNat 35 v) else .deadPoint (Fin.ofNat 35 v)
    | .model => .model (modelAt ap)
    | .edge _ p l =>
      let sym := chooseSym ap al fp fl p l
      let yes := build modelAt fuel (setBit2 35 ap p l) (setBit2 35 al l p) fp fl
      let f := applyForbOrbit 35 fp fl p l sym
      let no := build modelAt fuel ap al f.1 f.2
      let p := Fin.ofNat 35 p
      let l := Fin.ofNat 35 l
      if sym = 0 then .split p l yes no else .symSplit p l (Fin.ofNat 9 sym) yes no

def fromSeed (modelAt : Nat → ModelWitness) (fuel : Nat) (edges absent : List (Nat × Nat)) : Cert :=
  let a := addEdgeList 35 (treeEdgesList ++ edges) 0 0
  let f := addEdgeList 35 absent 0 0
  build modelAt fuel a.1 a.2 f.1 f.2

end SizedProgram

namespace Sized

private def join (tok : Nat) (yes no : Nat × Nat) : Nat × Nat :=
  let count := 1 + yes.1 + no.1
  let header := tok + (yes.1 <<< 16)
  (count, header ||| (yes.2 <<< 32) ||| (no.2 <<< (32 * (1 + yes.1))))

def encode : Cert → Nat × Nat
  | .deadPoint x => (1, x.val)
  | .deadLine x => (1, 35 + x.val)
  | .model _ => (1, 65535)
  | .split p l y n => join (70 + 35 * p.val + l.val) (encode y) (encode n)
  | .symSplit p l s y n =>
      join (70 + 35 * (35 * s.val + p.val) + l.val) (encode y) (encode n)

def decode : Nat → Nat → Cert
  | 0, _ => .deadPoint 0
  | fuel + 1, data =>
    let tok := data % 65536
    if tok < 35 then .deadPoint (Fin.ofNat 35 tok)
    else if tok < 70 then .deadLine (Fin.ofNat 35 (tok - 35))
    else if tok = 65535 then .model defaultWitness
    else
      let v := tok - 70
      let p := Fin.ofNat 35 (v / 35 % 35)
      let l := Fin.ofNat 35 (v % 35)
      let sym := v / 1225
      let leftBits := 32 * ((data >>> 16) % 65536)
      let yes := decode fuel ((data >>> 32) &&& ((1 <<< leftBits) - 1))
      let no := decode fuel (data >>> (32 + leftBits))
      if sym = 0 then .split p l yes no
      else .symSplit p l (Fin.ofNat 9 sym) yes no

end Sized
end Cage70.Checker
