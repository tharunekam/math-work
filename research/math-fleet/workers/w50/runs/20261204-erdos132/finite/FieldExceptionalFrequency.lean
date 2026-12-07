import FieldExceptionalSingletons
import FieldExceptionalLeafGeometry

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.FieldTables

/-- A directed upper-triangle selection on the core chart, plus one inward
spoke from every additional selected site, gives distinct unordered pairs. -/
theorem indexed_lower {n : Nat} [Nonempty (Fin n)] {A : Finset Plane} {D : ℝ}
    (f : Fin n ↪ Plane) (inside : ∀ i,f i∈A)
    (K : Finset (Fin n × Fin n)) (ordered : ∀ e∈K,e.1<e.2)
    (known : ∀ e∈K,dist (f e.1) (f e.2)=D)
    (O : Finset Plane) (outA : O⊆A) (outside : ∀ u∈O,∀ i,u≠f i)
    (hits : ∀ u∈O,∃ i,dist u (f i)=D) :
    K.card+O.card≤pairMultiplicity A D := by
  classical
  let mark := fun e : Fin n × Fin n => (f e.1,f e.2)
  have minj : Function.Injective mark := by
    intro a b eq
    exact Prod.ext (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq))
  let g := fun u : Plane => if h : u∈O then Classical.choose (hits u h) else Classical.choice inferInstance
  have hg (p : Plane) (hp : p∈O) : dist p (f (g p))=D := by
    simpa only [g,dif_pos hp] using Classical.choose_spec (hits p hp)
  let ext := fun u : Plane => (u,f (g u))
  have einj : Function.Injective ext := fun a b eq => congrArg Prod.fst eq
  let E := (K.image mark)∪(O.image ext)
  have dis : Disjoint (K.image mark) (O.image ext) := by
    apply Finset.disjoint_left.mpr
    intro z hz he
    obtain ⟨a,ha,eq⟩ := mem_image.mp hz
    obtain ⟨u,hu,ue⟩ := mem_image.mp he
    exact outside u hu a.1 (congrArg Prod.fst (ue.trans eq.symm))
  have sizeE : E.card=K.card+O.card := by
    rw [show E=(_∪_) from rfl,Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ minj,Finset.card_image_of_injective _ einj]
  have casesE {z : Plane × Plane} (hz : z∈E) :
      (∃ a∈K,mark a=z) ∨ (∃ u∈O,ext u=z) := by
    obtain h|h := mem_union.mp hz
    · exact Or.inl (mem_image.mp h)
    · exact Or.inr (mem_image.mp h)
  rw [←sizeE]
  apply oriented_le
  · intro e he
    rcases casesE he with ⟨a,ha,rfl⟩|⟨u,hu,rfl⟩
    · exact ⟨inside a.1,inside a.2,fun eq => (ordered a ha).ne (f.injective eq),known a ha⟩
    · exact ⟨outA hu,inside _,outside u hu _,hg u hu⟩
  · intro e he back
    rcases casesE he with ⟨a,ha,rfl⟩|⟨u,hu,rfl⟩
    · rcases casesE back with ⟨b,hb,eq⟩|⟨v,hv,eq⟩
      · have b1 : b.1=a.2 := f.injective (congrArg Prod.fst eq)
        have b2 : b.2=a.1 := f.injective (congrArg Prod.snd eq)
        exact (not_lt_of_ge (ordered a ha).le) (b1 ▸ b2 ▸ ordered b hb)
      · exact outside v hv a.2 (congrArg Prod.fst eq)
    · rcases casesE back with ⟨b,hb,eq⟩|⟨v,hv,eq⟩
      · exact outside u hu b.2 (congrArg Prod.snd eq).symm
      · exact outside v hv _ (congrArg Prod.fst eq)

/-- Distinct physical lengths consume disjoint directed fibers. -/
theorem five_sum {A n x R} (ctx : ElevenCoreContext A n x R) :
    (∑ i : Fin 5,pairMultiplicity A (R i.val))≤55 := by
  classical
  let F := fun i : Fin 5 => A.offDiag.filter (fun e => dist e.1 e.2=R i.val)
  have inj : Function.Injective (fun i : Fin 5 => R i.val) := by
    intro i j e
    exact Leaves.five_injective ctx (congrArg (fun t : ℝ => t^2) e)
  have dis : (Finset.univ : Set (Fin 5)).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact ne (inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have sub : (Finset.univ.biUnion F)⊆A.offDiag := by
    intro e he
    obtain ⟨i,_,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp h).1
  have le := Finset.card_le_card sub
  rw [Finset.card_biUnion dis,Finset.offDiag_card,ctx.size] at le
  have doubled : 2*(∑ i : Fin 5,pairMultiplicity A (R i.val))≤∑ i : Fin 5,(F i).card := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change 2*((F i).card/2)≤(F i).card
    omega
  omega

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.indexed_lower
#print axioms Erdos132.FieldTables.Exceptional.five_sum
