import ConditionalDirect

namespace W40PackedDirect
open W40Coloring W40Rules W40Atoms W40Direct

/-- Each 13-bit word gives the sparse atom code interpreted at that zero-based SAT variable. -/
def atomWords : Nat := 0xa77c7be5df3efa6fc77e5bf3dfa6f477a5bd3dea67c73e59f3cfa67473a59d3cea66c73659b3cda5fc6fe57f3bfa5f46fa57d3bea5ec6f657b3bda5e46f25793bca57c6be55f3afa5746ba55d3aea56c6b655b3ada5646b25593aca55c6ae5573aba4fc67e53f39fa4f467a53d39ea4ec67653b39da4e467253939ca4dc66e53739ba4d466a53539aa47c63e51f38fa47463a51d38ea46c63651b38da46463251938ca45c62e51738ba45462a51538aa44c626513389a3fc5fe4ff37fa3f45fa4fd37ea3ec5f64fb37da3e45f24f937ca3dc5ee4f737ba3d45ea4f537aa3cc5e64f3379a3c45e24f1378a37c5be4df36fa3745ba4dd36ea36c5b64db36da3645b24d936ca35c5ae4d736ba3545aa4d536aa34c5a64d3369a3445a24d1368a33c59e4cf367a2fc57e4bf35fa2f457a4bd35ea2ec5764bb35da2e45724b935ca2dc56e4b735ba2d456a4b535aa2cc5664b3359a2c45624b1358a2bc55e4af357a2b455a4ad356a27c53e49f34fa27453a49d34ea26c53649b34da26453249934ca25c52e49734ba25452a49534aa24c526493349a244522491348a23c51e48f347a23451a48d346a22c51648b345a1fc4fe47f33fa1f44fa47d33ea1ec4f647b33da1e44f247933ca1dc4ee47733ba1d44ea47533aa1cc4e6473339a1c44e2471338a1bc4de46f337a1b44da46d336a1ac4d646b335a1a44d2469334a17c4be45f32fa1744ba45d32ea16c4b645b32da1644b245932ca15c4ae45732ba1544aa45532aa14c4a6453329a1444a2451328a13c49e44f327a13449a44d326a12c49644b325a124492449324a11c48e447323a0fc47e43f31fa0f447a43d31ea0ec47643b31da0e447243931ca0dc46e43731ba0d446a43531aa0cc466433319a0c4462431318a0bc45e42f317a0b445a42d316a0ac45642b315a0a4452429314a09c44e427313a09444a425312a07c43e41f30fa07443a41d30ea06c43641b30da06443241930ca05c42e41730ba05442a41530aa04c426413309a044422411308a03c41e40f307a03441a40d306a02c41640b305a024412409304a01c40e407303a01440a405302a00c4064033016f7b3bd9becde5f7af7d7bcbcf5e72f355deadf56f2b3d59cacd55faaf957aabc4f7a77d3bc9cf4e7273537e9be4dea6f135e9ae4d6a6b13568ef46fa37919e8ce466a2fd17c8bd45e22bd15c8ad45622ad13e89e44ea27113689a3f79f7cfbc7cf3e71f34f7e7be3de9ef0f5e7ae3d69eb0f5679f3cf1e74f3879b3cd1e3cf1c78d3c61e2cf147893779b7cdbc6cf3671b34d7e6be35e9af0d5e6ae3569ab0d5669f34f1a74d3869b34d1a3cd1c68d3461a2cd1468933f99f8cfa67c33d99e8cf26782f7977cbbc5cf2e71734b7e5be2de96f0b5e5ae2d696b0b5659f2cf1674b3859b2cd163cb1c58d2c6162cb145892bf95f8afa57c2bd95e8af25782b795b8ada56c2b595a8ad25682b393bc9be4de267933899a4bf25f12f49784af25712b49584ab24f927893a49c24d926891e48e246923091648a24491fc8fc47d23e11ec8f447923c11bc8dc46d23611ac8d4469234119c8be45e22e91708b645a22c91608ae4561f78f7c7bc3cf1e70f3477e3be1de8ef075e3ae1d68eb075639f1cf0e7473839b1cd0e3c71c38d1c60e2c7143891bf8df86fa37c1bd8de86f23781b78db86da36c1b58da86d23681b38d7c6bc35d1ae0d6c6b43591ac0d5c6ac34f1a70d3469834b1a50d246903471a30d145de2df16f0b3c59c2cd15f8af857a2bc1578ab855a2ac1558a7c53c29d14e0a6c53428f1470a3451828b1450a244fe27e13e89f04f627a13c89e04de26e13689b04d626a13489a04ce25f12f09744b825b12d09644b025712b093c49c24d126092c494249124091c48c24511f88f847a23c11d88e847223811b88d846a2340f7877c3bc1cf0e7073437e1be0de86f035e1ae0d686b035619f0cf067433819b0cd063c31c18d0c6062c3141890bf85f82fa17c0bd85e82f21780b785b82da16c0b585a82d21680b3857c2bc15d0ae056c2b41590ac055c2ac14f0a7053429814b0a505242901470a3051427e13e09e84f027613a09c84e026e13609a84d025e12e09684b025612a09484a024e12609284902460ef06f837819e0ce06682fc17c0bd05e02bc15c0ad05602ac13e09e04e827013609a047823811a08c045822811207f03f01f40f807b03d01e40f006f03701b40d806b03501a40d006702f81780ba05c02d81680b205802b815809e04e026813009604a024812008e04602280fc07c03d01e00ec07403901c00dc06c03501a00bc05c02d01600ac054029014009c04c025012008c03e01e00e807003601a00c806002e01600a8050026012

def lookup (idx : Nat) := (atomWords >>> (13 * idx)) % 8192

noncomputable def valuation (h : Coloring) (idx : Nat) : Bool :=
  model (atomValue h) (lookup idx)

def represents (semantic : Atom × Bool) (numeric : Nat × Bool) : Bool :=
  lookup numeric.1 == encode semantic.1 && numeric.2 == semantic.2

/-- Logical validity requires one matching wire slot for each semantic alternative. -/
def rowValid (units : List W40Rules.Unit) (record wire : Nat) : Bool :=
  match fromRecord record with
  | none => false
  | some rule =>
    let slots := wireClause wire
    decide (rule.Valid units) && rule.clause.all (fun l => slots.any (represents l))

theorem row_sound {h : Coloring} {units : List W40Rules.Unit} {record wire : Nat}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    (checked : rowValid units record wire = true) :
    ∃ l ∈ wireClause wire, valuation h l.1 = l.2 := by
  cases hr : fromRecord record with
  | none => simp [rowValid,hr] at checked
  | some rule =>
    simp only [rowValid,hr,Bool.and_eq_true] at checked
    have cs := clause_sound hp hn hu (of_decide_eq_true checked.1)
    obtain ⟨⟨a,b⟩, ha, hb⟩ := List.any_eq_true.mp cs
    obtain ⟨⟨k,c⟩, hk, hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked.2 (a,b) ha)
    have hcode : lookup k = encode a := eq_of_beq (Bool.and_eq_true_iff.mp hs).1
    have hsign : c = b := eq_of_beq (Bool.and_eq_true_iff.mp hs).2
    refine ⟨(k,c),hk,?_⟩
    change valuation h k = c
    rw [valuation,hcode,model_encode,hsign]
    exact eq_of_beq hb

def checkedClause (units : List W40Rules.Unit) (record wire : Nat) : List (Nat × Bool) :=
  if rowValid units record wire then wireClause wire else [(0,false),(0,true)]

theorem checkedClause_sound {h : Coloring} {units : List W40Rules.Unit} (record wire : Nat)
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units) :
    ∃ l ∈ checkedClause units record wire, valuation h l.1 = l.2 := by
  unfold checkedClause
  split
  · exact row_sound hp hn hu (by assumption)
  · cases hb : valuation h 0 with
    | false => exact ⟨(0,false),by simp,hb⟩
    | true => exact ⟨(0,true),by simp,hb⟩

end W40PackedDirect
#print axioms W40PackedDirect.row_sound
#print axioms W40PackedDirect.checkedClause_sound

namespace W40PackedInfer

private def literal (wire slot : Nat) : Nat := (wire >>> (12 * slot)) &&& 4095
private def coord (literal : Nat) : Nat := W40PackedDirect.lookup (literal / 2 - 1)
private def low (x : Nat) : Nat := x &&& 15
private def mid (x : Nat) : Nat := (x >>> 4) &&& 15
private def high (x : Nat) : Nat := (x >>> 8) &&& 15

private def rule (tag a b c d e f flag : Nat) : Nat :=
  tag + (a <<< 4) + (b <<< 8) + (c <<< 12) + (d <<< 16) +
    (e <<< 20) + (f <<< 24) + (flag <<< 28)

def geometry (wire : Nat) : Nat :=
  let u := literal wire 0
  let v := literal wire 1
  let w := literal wire 2
  let z := literal wire 3
  let i := coord u
  let a := high i
  let b := mid i
  let c := low i
  let sign := u &&& 1
  if v == 0 then rule 9 a b c 0 0 0 sign
  else if i >= 4096 then
    rule (if a == 3 then 7 else 8) b c 0 0 0 0 0
  else if w == 0 then rule 3 a b c 0 0 0 0
  else
    let j := coord v
    let k := coord w
    let d := low j
    if z != 0 then
      let t := coord z
      if t >= 4096 then rule 6 a b c d (low k) 0 0
      else rule 2 a b c d (low k) (low t) 0
    else if k >= 4096 then rule (4 + sign) a b c d 0 0 0
    else if (v &&& 1) == sign then rule 1 a b c d (low k) 0 0
    else
      let slot := if high k == a then 0 else if mid j == b then 1 else if c == d then 3 else 2
      let flag := slot + 4 * (v &&& 1)
      if slot == 3 then rule 0 a b (mid j) d 0 0 flag
      else rule 0 a b c d 0 0 flag

end W40PackedInfer
namespace W40PackedValidate
open W40Data W40Cases

def validCase (i : Nat) (a b : Bool) : Bool :=
  let w := get wires 48 i
  !(get cases 4 i).testBit (W40DirectCase.caseIndex a b) ||
     W40PackedDirect.rowValid (unitsFor a b) (W40PackedInfer.geometry w) w

def allCases (i : Nat) :=
  validCase i true true && validCase i true false && validCase i false true && validCase i false false

def validRow (i : Nat) : Bool :=
  let w := get wires 48 i
  let g := W40PackedInfer.geometry w
  if (g % 16) = 9 then allCases i else W40PackedDirect.rowValid [] g w

def range (n i : Nat) : Bool :=
  match n with
  | 0 => true
  | k+1 => validRow i && range k (i+1)
end W40PackedValidate
