import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

namespace Erdos77Matched

/-- An arbitrary matching of the vertices can be given by a block
label and a one-bit slot inside it. For a two-vertex class i, the two
endpoints have names (i,false) and (i,true). A transversal chooses
one representative per class in mutually distinct matching blocks. -/
theorem two_per_class_representatives {I B : Type*} [Fintype I] (block : I × Bool → B)
    (slot : I × Bool → Bool) (encoding : Function.Injective (fun z => (block z,slot z))) :
    ∃ choose : I → Bool,Function.Injective (fun i => block (i,choose i)) := by
  classical
  let A (i : I) : Finset B := Finset.univ.image (fun b : Bool => block (i,b))
  have hall : ∀ T : Finset I,T.card≤(T.biUnion A).card := by
    intro T
    let X:=T ×ˢ (Finset.univ : Finset Bool)
    let Y:=(T.biUnion A) ×ˢ (Finset.univ : Finset Bool)
    have maps : Set.MapsTo (fun z : I × Bool => (block z,slot z)) X Y := by
      intro z hz
      refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨z.1,(Finset.mem_product.mp hz).1,Finset.mem_image.mpr ⟨z.2,Finset.mem_univ _,rfl⟩⟩
    have count : X.card≤Y.card := Finset.card_le_card_of_injOn _ maps encoding.injOn
    have two : (Finset.univ : Finset Bool).card=2 := by decide
    simp only [X,Y,Finset.card_product,two] at count
    omega
  obtain ⟨f,inj,uses⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  have pick (i : I) : ∃ b : Bool,block (i,b)=f i := by
    obtain ⟨b,_,value⟩:=Finset.mem_image.mp (uses i)
    exact ⟨b,value⟩
  choose choose value using pick
  refine ⟨choose,?_⟩
  intro i j eq
  apply inj
  simpa only [value] using eq

/-- Preassigned colors on matching blocks can remove at most that
many of the chosen representatives, uniformly over the entire system
of two-vertex classes. -/
theorem representatives_after_pins {I B : Type*} [Fintype I] (block : I × Bool → B)
    (slot : I × Bool → Bool) (encoding : Function.Injective (fun z => (block z,slot z)))
    (classes : Finset I) (pins : Finset B) :
    ∃ choose : I → Bool,Function.Injective (fun i => block (i,choose i)) ∧
      ∃ free ⊆ classes,(∀i∈free,block (i,choose i)∉pins) ∧ classes.card≤free.card+pins.card := by
  classical
  obtain ⟨choose,inj⟩:=two_per_class_representatives block slot encoding
  let hit:=classes.filter (fun i => block (i,choose i)∈pins)
  have sub:hit⊆classes:=Finset.filter_subset _ _
  have small:hit.card≤pins.card:=Finset.card_le_card_of_injOn _ (fun _ hi => (Finset.mem_filter.mp hi).2) inj.injOn
  refine ⟨choose,inj,classes\hit,Finset.sdiff_subset,?_,?_⟩
  · intro i hi blocked
    have parts:=Finset.mem_sdiff.mp hi
    exact parts.2 (Finset.mem_filter.mpr ⟨parts.1,blocked⟩)
  · rw [Finset.card_sdiff_of_subset sub]
    have le:=Finset.card_le_card sub
    omega

end Erdos77Matched

#print axioms Erdos77Matched.two_per_class_representatives
#print axioms Erdos77Matched.representatives_after_pins
