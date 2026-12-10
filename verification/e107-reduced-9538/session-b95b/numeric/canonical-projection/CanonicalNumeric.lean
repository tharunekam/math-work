import Init

/-! Computational projection of the exact original selectedBase generator.
Every retained original declaration is copied byte-for-byte, including its body.
Only unused semantic declarations and proofs are omitted. See manifest.json.
This module establishes no geometric theorem or full-target stock acceptance.
-/

namespace OMA.E107ReachBridge
abbrev Point := Fin 16

end OMA.E107ReachBridge

namespace Fleet107
structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited, DecidableEq, Repr

def Clause.both (a b : Clause) : Clause := ⟨a.pos ||| b.pos, a.neg ||| b.neg⟩

end Fleet107

namespace OMA.E107ReachCNF
open OMA.E107ReachBridge
open Fleet107

inductive Atom where
  | unused
  | orient (a b c : Point)
  | upper (a c d : Point)
  | lower (a c d : Point)
  | endpoint (a d : Point)
  | five (a d e : Point)
  deriving Inhabited, DecidableEq

private def pairs (n : Nat) := n * (n-1) / 2
private def triples (n : Nat) := n * (n-1) * (n-2) / 6

private def lexTriple (n a b c : Nat) : Nat :=
  triples n - triples (n-a) + (pairs (n-1-a) - pairs (n-b)) + (c-b)

private def shortChainId (a c d : Point) :=
  561 + 2 * (lexTriple 15 a.val (c.val-1) (d.val-1) - 1)

private def endpointId (a d : Point) :=
  1471 + (455 - triples (15-a.val)) + (pairs (14-a.val) - pairs (17-d.val))

def Atom.index : Atom → Nat
  | .unused => 0
  | .orient a b c => lexTriple 16 a.val b.val c.val
  | .upper a c d => shortChainId a c d
  | .lower a c d => shortChainId a c d + 1
  | .endpoint a d => endpointId a d
  | .five a d e => endpointId a d + (e.val-d.val)

private inductive Row where
  | packet (a b c d : Point) («omit» : Fin 4) (s : Bool)
  | start (a b c d : Point) (s : Bool)
  | flag (a c d : Point) (s : Bool)
  | turn (a c d : Point) (s : Bool)
  | extend (a c d e : Point) (s : Bool)
  | avoid (a d e b : Point)
  | stop (a d e f : Point)
  | central (i : Fin 4)

private abbrev Lit := Atom × Bool
private def chainAtom (s : Bool) (a c d : Point) : Atom :=
  if s then .upper a c d else .lower a c d

private def Row.lits : Row → List Lit
  | .packet a b c d «omit» s =>
    let x := Atom.orient a b c
    let y := Atom.orient a b d
    let z := Atom.orient a c d
    let w := Atom.orient b c d
    match «omit».val with
    | 0 => [(y,s),(z,!s),(w,s)]
    | 1 => [(x,s),(z,!s),(w,s)]
    | 2 => [(x,s),(y,!s),(w,s)]
    | _ => [(x,s),(y,!s),(z,s)]
  | .start a b c d s =>
    [(.orient a b c,!s),(.orient b c d,!s),(chainAtom s a c d,true)]
  | .flag a c d s => [(chainAtom s a c d,false),(.endpoint a d,s)]
  | .turn a c d s => [(chainAtom s a c d,false),(.orient a c d,s)]
  | .extend a c d e true => [(.upper a c d,false),(.orient c d e,false)]
  | .extend a c d e false => [(.lower a c d,false),(.orient c d e,true),(.five a d e,true)]
  | .avoid a d e b => [(.five a d e,false),(.orient a b e,false)]
  | .stop a d e f => [(.five a d e,false),(.orient d e f,true)]
  | .central i => match i.val with
    | 0 => [(.orient 6 7 8,true)]
    | 1 => [(.orient 6 7 9,true)]
    | 2 => [(.orient 6 8 9,false)]
    | _ => [(.orient 7 8 9,false)]

private def points := List.finRange 16
private def afterP (a : Point) := points.filter (fun b => decide (a < b))
private def gap (a : Point) (k : Nat) := points.filter (fun b => decide (a.val+k ≤ b.val))

private def quadRows : List Row :=
  points.flatMap fun a => (afterP a).flatMap fun b => (afterP b).flatMap fun c =>
    (afterP c).flatMap fun d =>
      ((List.finRange 4).flatMap fun i => [Row.packet a b c d i false, .packet a b c d i true]) ++
        [.start a b c d true, .start a b c d false]

private def chainRows : List Row :=
  points.flatMap fun a => (gap a 2).flatMap fun c => (afterP c).flatMap fun d =>
    [Row.flag a c d true, .flag a c d false, .turn a c d true, .turn a c d false] ++
      ((afterP d).flatMap fun e => [.extend a c d e true, .extend a c d e false])

private def fiveRows : List Row :=
  points.flatMap fun a => (gap a 3).flatMap fun d => (afterP d).flatMap fun e =>
    ((points.filter (fun b => decide (a < b ∧ b < e))).map fun b => Row.avoid a d e b) ++
      ((afterP e).map fun f => Row.stop a d e f)

private def rows : List Row :=
  ((quadRows ++ chainRows) ++ fiveRows) ++ (List.finRange 4).map Row.central

private def literalMask (x : Atom) (s : Bool) : Clause :=
  if s then ⟨2^x.index, 0⟩ else ⟨0, 2^x.index⟩

private def encode : List Lit → Clause
  | [] => ⟨0,0⟩
  | (x,s) :: rest => (literalMask x s).both (encode rest)

def base : Array Clause := (rows.map fun r => encode r.lits).toArray

def raw : Array (Array Nat) :=
  (rows.map fun r => (r.lits.map fun p => 2*p.1.index + (if p.2 then 0 else 1)).toArray).toArray

-- Public count observations for bounded kernel cost diagnostics.
def quadRowCountView := quadRows.length
def chainRowCountView := chainRows.length
def fiveRowCountView := fiveRows.length
def rowCountView := rows.length

end OMA.E107ReachCNF

namespace OMA.E107TraceSolver
open Fleet107

private abbrev RawClause := Array Nat

private def varId (l : Nat) := l / 2

private def maskClause (c : RawClause) : Clause :=
  c.foldl (fun acc l =>
    let b := (1 : Nat) <<< (varId l)
    if l % 2 = 0 then ⟨acc.pos ||| b, acc.neg⟩ else ⟨acc.pos, acc.neg ||| b⟩) ⟨0,0⟩

-- Public observation alias; the original private definition above is unchanged.
def maskClauseView (c : Array Nat) : Clause := maskClause c

end OMA.E107TraceSolver

namespace E107VerifiedSelection

private def chooseFrom (keep : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs =>
    if keep i then x :: chooseFrom keep (i+1) xs else chooseFrom keep (i+1) xs

def select (mask : Nat) (rows : Array α) : Array α :=
  (chooseFrom mask.testBit 0 rows.toList).toArray

end E107VerifiedSelection

namespace OMA.E107CompactProof
open OMA.E107ReachCNF

private def selectedMask : Nat := 0x1e3fe3ffffff83403cd3c1000000fdfbf7efdfbf7efdfbf3efdf807cfcfcfcfcfcfcfcfcfcfcbc9c8cf88000000000007eff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfcfe7f3f9fc80000000000000007effbfeffbfeffbfeffbfeffbfeffbfeffbfeffbfcffbfeffbfee00000fbbeefbbeffa7effbfeffbfeff0000007effdffbff7feffdffbff7feffdffbff7feffdffbff7fcffdff3ff7fef000fbdf7bef7defbff5feffdffbff7feffdff80087ef7dffbff7feffdffac087e0000000fdf000fdffdf000fdffdffdf000fdffdffdffdf000fdffdffdffdffdf0000007df7df7df7dffd7000fdffdffdffdffdffd70200007dffdffdffdffdffd7020fcf000800fdffdffdffdffd71f0feffc800000020000008007efc001000fdffefc001000fdffefff7e0008007efff7ffbffdf8000000fbf7dfbefdf7ffaf0004003f7ffbffdffefff5e0400004003f7ffbffdffefff5e040fcf8002001fbffdffefff7ffaf1f07f7ff2e0008006003f7ffbffdffebc7c1fdffcc7f6000000020000002000c0000008003000fdfc0008003000fdfff7f0002000c003f7ffdfff7f00000004001f7f7dfdf7ffd7c0008003000fdfff7ffdfff5f02000008003000fdfff7ffdfff5f0203f3f0002000c003f7ffdfff7ffd7c7c0fefff2f0002000c003f7ffdfff7ffd7c7c0fefff37fefc0008003000fdfff7ffdfff5f0f03fbffceffbffee0301cfbf0f0fcfffcfbfc3cff3fc77fdff7f7fdfffe14d4d5155cbfffefffbaebffd2aaaaa8aa828a8aa2aa0aa02ffffffffffffffcfffffffffeffffffffffffc011515455455500002efffffffffffffefffffffffcfffffffffffff219fdfb7ff7feaaa80d1f3fcffefff955501550263f8fffebfffffebffffffffcbffffffffffff219ffff7ff7fffffe831ffffffffffdfffd1ff8002777cdfcdff33ff05ffb2aa86223b8fffe3fffffe3ffffffffe3ffffffffffff059ddff7ff7ffffffa2fffffffffffffffd1ffb40e7f7fdffdfff3ffb7ffbaaa86809b3fcdfceff3fff35ffceffec6ffeec00741c7f061fdfb061fdff7ff069fdff7ff7ffc10777ddffdfff7ffe021fdff7ff7ffdfffc7fed021fdff7ff7ffcfffd7fef2aa1a020edfb7ff3ffdfffd7ffb3ffbf3ffbb000232ecfccffb7ffb1ffccbfec4bfee02ffff40000002000081ff001c1ff7ff001e1ff7fb7fec00505cd7ed7ff7ffa00081ff7ff7ffdfffc7fef001c1f37fb7ffc7ffd7fef2aa1a000c1f97fb3ffdfffd7fff3ffbf1ffbbc00202ccfccffb7ffb1ffecbfefcbfeef2ffffc00080a12f33fccbfcc5ff32ffb32ffb8cbffff0bffffc0000002000080a000080a02aa001c1f07fa7fec00505417c15f357f200080aa7fb7fedfffc7fe100081f07f37fcc7fcd5fe52aa1a00081f07f13fedffed7ff73ffbb3ffbbc0020280fc4ffb7ffb17fdcbfefcbfeef2fffff00080a02f13fecbfcc5ff72ffbf0ffbbcbffffcbffffe00080a12b12fccbfcc1ff32ffb32ffb8caffeecaffefd2bffffc26e93d0433f03c0e0311f0333ccf61c8f33f0300c0311f0311c03c0ccf33f0311c0361c0713d8723c0fc0f0300c0300c0300c0340c0300f0300c0301c4740f0311d03c0f01204034048311f0120c4761d8521c47334cfc0c0300c03c0c0300f0300c87c0c0b00e0300c8bc0c0b23f03c08020088a22882c088a229868288a229862388c00802008020088a0080280a02008022188e2380280a0280a0280c0300c0300c0300e0300c03c0c0300c0300c03c0c0300f03c0c0300c0300c0380c0300f03c0c4700f03c0f02008030080300d8600c0361f0200c0332ccf3380200a0280a0280c0300e0b00e0bc148b22ccf3348b32ccf33f0100501405014050000401004010040000c0300c0380c0300c0300c03c0c0300e0300c03c0c0300f03c0c0300e0300c03c0c0300f03c0c0302f03c0f00000030080300f0200c03c0f0200c0340d8761c4700d0741f03c0c0300e0302c03c088b02f03c088b22d8761f0322c8b23d8761f000080360d87c08cc20c0300c0300c03c0c0300d83c080300c8733ccc00c0310e4b61cce00c0320ccf33cce22c8922ccf33f136544501c02000038080000c0000c03c080000e0000c03c080300f03c080000c0000c03c080300f03c080300f03c0f00000030000300f0000c0340f0000c0340f03c004700f03c0f03c080200e0200c038080302e03c080322f03c0e0222c8321f03c0f000080300c83c0f002000000c0000c03c000300d036080300c87c0ccc00c0310e4b92e4a00c0312d8361f022208b22ccb32d87c04450100200e0200c0b2080300c872380300c8b21ccc00c0320ccf31cce0080300cc733f039608922ccf33ccf61f033300a02c0b33ccf33ccfc0d840080000e02000030000300f00000030000300f0000c03c0f02000030000300f0000c0380f0000c03c0f03c000000c0000c034000300d03c000100f0340f000040340f03c0f00008030080300e0200c0382f0200c0320c87c080300c83c0f03c000000c0380e0b82082000030000300c0000c0300e0000c0300d079200200c03c0e4b9200300d03c0f03c08882288320d8761d8511406000030000300c8200c0320e0a00c0360e0b9380200c8390d873300300c0332ccfc0f0200c0322cc333d8761ccc08c0300ccf31ccf33f032300000c0000c032200300e032100200c8b22cc400c0320c8332cc40000300c0331ccf9080300c8322dcf33e4b3300200c0322c8733ccf33c8c00c0322ccf33ccf33ccf33f000000000c00000020000000e00000020000000e000000380e00000020000000e000000380e000000300c038000000000004030000100c030000100c0300d000040300c43c0f00000020000200e000000380e000000380e038000200e0380f03c000000c0300c0340080000010000000c000040300e000040300c036100000c0320d873300100c4310f03c09800080320c83c0f0111404000020000200e000080380e000000380e03c000200c0360f03c000000c0330ccbc0ccc0080320c8330f0392ccc0000300c8330ccf33f038200000c00008038000200c8bc000200c8322f000080320e0330f000000300c8330e433300200cc330ccb33e4b6100000c0330cc733cc761e080080322ccf31ccf33ccf33e48000020000300e000084320c880080382e032000210c8b80c873300000c0310c4330d840080330cc392f03c0c4c0080320c8331cc332d87c000000c8331ccf33ccf33e4b3300000c8b33ccf33ccf33ccf33d8c00000000000000000000008000000000000008000000200c0000000000000080000002008000000300c038000000000000000000000000000000040300c000000100c0300c000000000000008000000200e0000002008038000000a0380e03800000000200c030008000000000000080000002008000000300c03000000000200c03000000040100c03408000000200e0380e01114040000000000008000000200c000000200e03800000080380e03800000040300c0380e000000200e0380f03c0d000000100c0380f03c0d038000000000000020000000802800000080300c000000200c0380f000000100c0300d03000000088380e03c0f03c00000000300c03c0f0340f000000300c0380f03c0f03c0f000000000000008800000200e000000200e03800000080300e03800000000200c03c0e000000200e0380f03c0c400000200c0380f03c0d038000000c0380e03c0f0390f03c00000080320c8b40f0390f03c0f000000000000008800000200e400000230cc3300000088330cc3900000000310e4390e000000220e4330ccb32d000000320cc330cc330cc7820000088330cc332cc331ccf610000088332cc332ccb31ccf33f000000220ccb32ccb22ccf33ccf61d8400000000000000000000008000000000000008000000200800000000000000800000020080000002008828000000000000000000000000000000000000000000010040300c0000000000000080000002008000000200802800000080200a03800000000000802000800000000000008000000200800000020080200000000000000000000004010040300800000020080380e01004040000000000008000000200800000020080200000008020080200000004010040300c00000020080380e0380c400000000c0300c0300d038000000000000020000000802000000080200800000020088200c80000000040100c03000000080280a0380f03100000000300c0300c0340e000000200c0300e0320d03c0f000000000000008000000200800000020080200000008020080320000000000040300c00000020088380e0380c40000000040300c0300d03800000080320c0380e0340f03c00000080200c8300c0340f03c0f000000000000008000000200800000020080220000008020088300000000000040100c00000020088280e0380c00000020080300c0300d03800000080200c8320e0340f03c00000080220c8380e0300f03c0f00000020088300c8320d0360d8360f000000000000008000000200880000020088280000008022088320000000000000100c00000020088220c8b82c00000020080200c8300c4380000008022088320c8310e0361000008022088322c8300e0361d84000020088320c8322c4333cc360d840000200c0320c8b22c4333ccb92e4bc0
private def selectedBase := E107VerifiedSelection.select selectedMask base
private def selectedRaw := E107VerifiedSelection.select selectedMask raw

-- Public observation aliases for independent numeric checks only.
def selectedBaseView := selectedBase
def selectedRawView := selectedRaw
def selectedMaskView := selectedMask

end OMA.E107CompactProof
