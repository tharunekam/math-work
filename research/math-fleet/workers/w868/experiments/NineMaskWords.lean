module
prelude
public import W868Draft.NineMaskSemantics

@[expose] public section
namespace W868.NineMasks.Words

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Bit `s` of coordinate `v` records whether `v` belongs to the mask `s`. -/
def coordinates : Array Nat := #[8938538619961731399716016665470564084986243880394928918482374295814509353382364651201249532111268951793354572124324033902502588541297713297622432670722730,10726246343954077679659219998564676901983492656473914702178849154977411224058837581441499438533522742152025486549188840683003106249557255957146919204867276,12619113345828326681952023527723149296451167831145782002563351947032248498892750095813528751215909108414147631234339812568238948528890889361349316711608560,13355637471071225126423931515722554897411352724014212858744092333045803858750303603351283347590378511628981150567083381395178964979993470452478654262869760,13407603346151304507647333602124270744930157291580986197148043437687863763597662002711256755796972443613438635551055889478487182262900810351549134401372160,13407807926820848549984871490950625460264621687587329935306297008442977448960781863686381587396241115434734742314166555940848600484775015044616064818216960,13407807929942597098847186273910239236969444018900783322580063136098668673514857287274768220802268387129003177701362428774192761570871467260109520434626560,13407807929942597099574024998205846127439963814395998898511282403621620416268583029620646167694378705270794824322841769944638336182637648515027502377205760,13407807929942597099574024998205846127479365820592393377723561443721764030073431184712636981971479856705023170278632780869088242247907112362425735876444160]

def coordinate (v : Vertex) : Nat := coordinates[v.val]!

theorem coordinate_bit (v : Vertex) (s : Mask) :
    (coordinate v).testBit s.val = s.val.testBit v.val := by
  have table : ∀ v : Vertex, ∀ s : Mask,
      (coordinate v).testBit s.val = s.val.testBit v.val := by decide
  exact table v s

/-- Sixteen is larger than every attachment cardinality, so no fields overlap. -/
def packedCosts : Nat := 19255054270729893008491005534149248252256602926781282732690012290033276866808550227997693622604181043369877307314662111123331664736047184874077759948250443227256975055791411108947596559321109802036954624006373818143946017559684403162578529602068048730946422771823999999239149825717005481632390412975320206440279958629013623038381969796702446623878923952740084796477918444418310443408990755144638227854376788458924235859745937832180260096754594561627738988715237553750525742696058226208231293151672720457407743312923599856247524705366024968272077418776390695019160354360691986468851967610039890687248939048398439391504

def fastCost (s : Mask) : Nat := (packedCosts >>> (4*s.val)) % 16

theorem fastCost_eq (s : Mask) : fastCost s = cost s := by
  have table : ∀ s : Mask, fastCost s = cost s := by decide
  exact table s

def unionWords : List Nat → Nat
  | [] => 0
  | word :: rest => word ||| unionWords rest

theorem unionWords_bit (words : List Nat) (i : Nat) :
    (unionWords words).testBit i = words.any (fun word => word.testBit i) := by
  induction words with
  | nil => exact Nat.zero_testBit i
  | cons word rest ih =>
    simp only [unionWords,Nat.testBit_or,List.any_cons,ih]

def colourWord (c : Nat) (k : Fin 4) : Nat :=
  unionWords (((List.finRange 9).filter (fun v => decide (paint c v = k))).map coordinate)

theorem colourWord_bit (c : Nat) (k : Fin 4) (s : Mask) :
    (colourWord c k).testBit s.val =
      (support s).any (fun v => decide (paint c v = k)) := by
  unfold colourWord
  rw [unionWords_bit,List.any_map,List.any_filter]
  unfold support
  rw [List.any_filter]
  apply List.any_congr rfl
  intro v
  simp only [Function.comp_apply,coordinate_bit]
  exact Bool.and_comm _ _

def blockWord (c : Nat) : Nat :=
  ((colourWord c 0 &&& colourWord c 1) &&& colourWord c 2) &&& colourWord c 3

private theorem four_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have all : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  exact all k

theorem blockWord_bit (c : Nat) (s : Mask) :
    (blockWord c).testBit s.val = blocks s c := by
  apply Bool.eq_iff_iff.mpr
  simp only [blockWord,Nat.testBit_and,colourWord_bit,Bool.and_eq_true_iff,
    blocks,decide_eq_true_eq]
  constructor
  · intro h k
    rcases four_cases k with rfl | rfl | rfl | rfl
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · intro h
    exact ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩

def triangleWord (t : Triple) : Nat :=
  (coordinate t.1 &&& coordinate t.2.1) &&& coordinate t.2.2

theorem triangleWord_bit (t : Triple) (s : Mask) :
    (triangleWord t).testBit s.val =
      ((s.val.testBit t.1.val && s.val.testBit t.2.1.val) && s.val.testBit t.2.2.val) := by
  simp only [triangleWord,Nat.testBit_and,coordinate_bit]

private theorem mask_power (s : Mask) (v : Vertex) (yes : s.val.testBit v.val = true) :
    s.val &&& 2^v.val = 2^v.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases equal : v.val = i
  · rw [← equal]
    simp only [Nat.testBit_and,Nat.testBit_two_pow,decide_true,yes,Bool.and_self]
  · simp only [Nat.testBit_and,Nat.testBit_two_pow,equal,decide_false,Bool.and_false]

private theorem triangle_inside (t : Triple) (s : Mask)
    (hit : (triangleWord t).testBit s.val = true) : s.val &&& triMask t = triMask t := by
  rw [triangleWord_bit] at hit
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  unfold triMask
  rw [Nat.and_or_distrib_left,Nat.and_or_distrib_left,
    mask_power s t.1 a,mask_power s t.2.1 b,mask_power s t.2.2 c]

def legalWord (triangles : List Triple) : Nat :=
  (2^512-1) ^^^ unionWords (triangles.map triangleWord)

theorem legalWord_true {triangles : List Triple} (s : Mask)
    (legal : fastLegal triangles s = true) : (legalWord triangles).testBit s.val = true := by
  have absent : triangles.any (fun t => (triangleWord t).testBit s.val) = false := by
    apply List.any_eq_false.mpr
    intro t inside hit
    have noTriangle := List.all_eq_true.mp legal t inside
    have different : s.val &&& triMask t ≠ triMask t := of_decide_eq_true noTriangle
    exact different (triangle_inside t s hit)
  unfold legalWord
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,unionWords_bit,List.any_map]
  change (decide (s.val < 512) ^^ triangles.any (fun t => (triangleWord t).testBit s.val)) = true
  rw [show decide (s.val < 512) = true from decide_eq_true s.isLt,absent]
  rfl

end W868.NineMasks.Words

#print axioms W868.NineMasks.Words.coordinate_bit
#print axioms W868.NineMasks.Words.fastCost_eq
#print axioms W868.NineMasks.Words.blockWord_bit
#print axioms W868.NineMasks.Words.legalWord_true
