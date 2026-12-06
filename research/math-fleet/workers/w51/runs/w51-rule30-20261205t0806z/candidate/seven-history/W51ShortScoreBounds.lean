import W51PairPotential

/-! Interval bounds for the 666 nodes of the 18-bit score.
Each 25-bit record contains a lower leaf value, an upper leaf
value, and the remaining depth. Every branch record is checked. -/

namespace W51.ShortScoreBounds
open W51.PairPotential

private def records : Nat := 0x240200110100088040040040020020010008007808003c02001e02000e008007008003804001a00800d010016804003404001802002c00800600600b001001801002c01000580800ac01001601802b00801580800ac03005601000b00c015802002c02005402002a00400500400a804005401802a00400500600a802005401802a00400500600a802005402002a008015004002803005400800a00801480800a401001201002901002480600a40100120180290080148060124010012020029008014804002402005202002900400480600a402005201802900400480600a402005202002900400480600a4010012010028010014002002002005002004800c014002002003005001804800400400800a002005001002801001400601200200500100280100240020020030050018045008014002002003005001002800c0240020020040090010028008004006012001001001802800c014002002003005002002800400400600a0010010010027010023802001c02004e02004700c013806009c04004c01002700c023804009c02004e018047004003806011002004e00800700c023802001c04008e01002700c023806011c01000e018041008013804009c04008e018027004003806011c03008e008007010013804009c02004e020027010023806009c02004e018047004003808011c02004e010007004003806009c03004e00800700c013808009c01000e010026010023002001803008c020026008013004009801000c01804600c023008011802004c01804600c023002001802004c02004600c023006011803008c01002600c023006011803008c018046004003006010c02004c00800600c023006011802004c02004600c013006009402004c018046008013004009803008c018043008013002001403008c00800600c023004009803008c01804600c023006011801000a018046004003008011802004c020026010023004009403008c008006010023004009802000601802600c010804009804008c008006008012808011401000a018045010022804009401000a01804500c022808011402004a01804500c022802001402004a02004500c022806011402004a01804500c021006011001000a018042008012802001403008a01804500c022804009402004a01804300c022806011402004a008005004002806011402004a020065010022006011403008a018045010022804009403008a00800500c022806009402004a01002500c022806011403008a01002500c022802001402004a02004500c022806011403008a018045004002806011401000a010025010022806011403008801002500c022806010802004a00800400c022802001403008a01002500c022806011403008a01804400c022808011402004a01802500c022804009401000a020045008012804000803004a0180450040020080110030088020064008012002001003008601804401002200400900300880080030080120080110030088018044008012006011003008801804400c022006011002004801002400c022006011002004800800400400200601100200480200640100220060110040088010024004002006011002004801804400c0220040090030088008004008012008019001000801002300c022006011001000801804400c0220060110030086018044008012006011002004802006300801200400100300880200440040020060110030088010024004002006011004008601002200c022002001002004802004400c022006011003008600800400c0208040090010008018044008012004009002004800800400c02100400900400c801804400c022006011003008801002400c022004009002004801804400c0220060110020048010024010022006011003008801804400c0218020010030088008004008012008011003008601002200c022006010402004200800300c022002001003008801002100c022006010c0300880200440080120060110010008018044008010806011003008800800300c021804008c01000602006300c021806010802004601002300c021804008c010006008003010021808018c01000601804200c021804008c020046008003008011806010c010006018043008011004008c02000602004300c021808018c04008601804300c021806010c020046008003010031806010c030086010023004001802000c03008601002300c021804008c03008601002300400100801080400c600800300c0218080188020046018041004001808010c02004601804200c0218040088020044008003010031808010c030086020043008011802000c020044008003010031802000c0200440180430040018060108030086010023010031804000c030086008003008010806010802004602006100c021802000c020046010023004001806010402004601804300c021806010c03008601002300c021804008c02004601804300c021804008c02004202004300c021002000c030086008003008011808010c03008401002300c021006010c03008601002300c021808010c020044018043004001806010c020046018042010031008010801000401002200400100601080100020200620100310020008040084020061010031008010803008401002200800100801080400840100220080108080108010004018042010031008010802004402006200c020802000801000401002200400100601080400c4010002004001004008801000201002200c020802000802004402006200c020804008403008401002200c021006010403008401002200c0208080104040082020061008000802000402004200800100c0208080184020042018040010040006018002008000802000000
private def record (n : Nat) : Nat := records >>> (25*n)
def lower (n : Nat) : Nat := record n%1024
def upper (n : Nat) : Nat := (record n/1024)%1024
private def depth (n : Nat) : Nat := (record n/1048576)%32

private def Edge (n c : Nat) : Prop :=
  c<666 ∧ depth c<depth n ∧ lower n≤lower c ∧ upper c≤upper n

private def Good (n : Nat) : Prop :=
  depth n≤18 ∧ if n<5 then lower n=n ∧ upper n=n
    else Edge n (low n) ∧ Edge n (high n)

private instance (n : Nat) : Decidable (Good n) := by
  unfold Good Edge
  infer_instance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem table : ∀ n : Fin 666, Good n.val := by decide +kernel

private def child (n : Nat) (b : Bool) : Nat := if b then high n else low n

private theorem child_ok (n : Nat) (inside : n<666) (branch : ¬n<5) (b : Bool) :
    Edge n (child n b) := by
  have h := (table ⟨n,inside⟩).2
  change (if n<5 then lower n=n ∧ upper n=n else Edge n (low n) ∧ Edge n (high n)) at h
  rw [if_neg branch] at h
  cases b with
  | false => exact h.1
  | true => exact h.2

private theorem range_aux (word fuel n : Nat) (inside : n<666) (large : depth n<fuel) :
    lower n≤read word fuel n ∧ read word fuel n≤upper n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    by_cases leaf : n<5
    · have h := (table ⟨n,inside⟩).2
      change (if n<5 then lower n=n ∧ upper n=n else Edge n (low n) ∧ Edge n (high n)) at h
      rw [if_pos leaf] at h
      change lower n≤(if n<5 then n else read word fuel (child n (word.testBit (bitIndex n)))) ∧
        (if n<5 then n else read word fuel (child n (word.testBit (bitIndex n))))≤upper n
      simp only [if_pos leaf]
      exact ⟨Nat.le_of_eq h.1,Nat.le_of_eq h.2.symm⟩
    · let c := child n (word.testBit (bitIndex n))
      have h : Edge n c := child_ok n inside leaf _
      have next := ih c h.1 (by have := h.2.1; omega)
      change lower n≤(if n<5 then n else read word fuel c) ∧
        (if n<5 then n else read word fuel c)≤upper n
      rw [if_neg leaf]
      exact ⟨Nat.le_trans h.2.2.1 next.1,Nat.le_trans next.2 h.2.2.2⟩

private theorem stable (word first other n : Nat) (inside : n<666)
    (hf : depth n<first) (hg : depth n<other) :
    read word first n=read word other n := by
  induction first generalizing other n with
  | zero => omega
  | succ first ih =>
    cases other with
    | zero => omega
    | succ other =>
      by_cases leaf : n<5
      · change (if n<5 then n else read word first (child n (word.testBit (bitIndex n))))=
          (if n<5 then n else read word other (child n (word.testBit (bitIndex n))))
        simp only [if_pos leaf]
      · let c := child n (word.testBit (bitIndex n))
        have h : Edge n c := child_ok n inside leaf _
        change (if n<5 then n else read word first c)=(if n<5 then n else read word other c)
        simp only [if_neg leaf]
        exact ih other c h.1 (by have := h.2.1; omega) (by have := h.2.1; omega)

def value (word n : Nat) : Nat := read word 19 n

theorem value_range (word n : Nat) (inside : n<666) :
    lower n≤value word n ∧ value word n≤upper n :=
  range_aux word 19 n inside (by have bound : depth n≤18 := (table ⟨n,inside⟩).1; omega)

def advance (n bit : Nat) (b : Bool) : Nat :=
  if n<5 then n else if bitIndex n=bit then child n b else n

theorem advance_inside (n bit : Nat) (b : Bool) (inside : n<666) :
    advance n bit b<666 := by
  by_cases leaf : n<5
  · simpa only [advance,if_pos leaf] using inside
  · by_cases sameBit : bitIndex n=bit
    · simpa only [advance,if_neg leaf,if_pos sameBit] using (child_ok n inside leaf b).1
    · simpa only [advance,if_neg leaf,if_neg sameBit] using inside

theorem advance_value (word n bit : Nat) (inside : n<666) :
    value word (advance n bit (word.testBit bit))=value word n := by
  by_cases leaf : n<5
  · simp only [advance,if_pos leaf]
  · by_cases sameBit : bitIndex n=bit
    · subst bit
      let c := child n (word.testBit (bitIndex n))
      have edge : Edge n c := child_ok n inside leaf _
      have maxDepth : depth n≤18 := (table ⟨n,inside⟩).1
      have smaller := edge.2.1
      have stableHere := stable word 19 18 c edge.1 (by omega) (by omega)
      change read word 19 (advance n (bitIndex n) (word.testBit (bitIndex n)))=
        (if n<5 then n else read word 18 c)
      rw [if_neg leaf]
      change read word 19 (if n<5 then n else
        if bitIndex n=bitIndex n then c else n)=read word 18 c
      rw [if_neg leaf,if_pos rfl]
      exact stableHere
    · simp only [advance,if_neg leaf,if_neg sameBit]

theorem root_value (word : Nat) : value word 665=potential word := rfl

#print axioms lower
#print axioms upper
#print axioms value
#print axioms value_range
#print axioms advance
#print axioms advance_inside
#print axioms advance_value
#print axioms root_value
end W51.ShortScoreBounds
