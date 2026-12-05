module
public import ProjectionGroup
public section
namespace Erdos132.Coverage.ProjectionRepresentative
open Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProjectionGroup
open Erdos132.Coverage.ProjectionCell

@[expose] def representative (p : Key) (y : Nat) : Cell :=
  ⟨p.k,p.pair,p.base,if p.pair then p.first else y,y,p.shade,0⟩

/-- The unused second row and mutual colour of a one-site extension never
affect any off-diagonal edge. The witness word also plays no part in its graph. -/
theorem embeds_representative (c : Cell) :
    Embeds (graph c) (graph (representative (key c) (value c))) := by
  cases c with
  | mk k p base x y shade word =>
    cases p
    · refine ⟨id,id,fun _ _ h => h,fun _ _ h => h,?_⟩
      intro i j ne
      have hi : i.val<k+1 := i.isLt
      have hj : j.val<k+1 := j.isLt
      have distinct : i.val≠j.val := fun h => ne (Fin.ext h)
      have ha : min i.val j.val<k := by omega
      by_cases hb : max i.val j.val<k
      · simp [representative,key,value,graph,hb]
      · have eq : max i.val j.val=k := by omega
        simp [representative,key,value,graph,ha,eq]
    · exact ⟨id,id,fun _ _ h => h,fun _ _ h => h,fun _ _ _ => rfl⟩

/-- A set bit in a certified group gives an actual embedded catalogue
obstruction in the canonical local graph at that index. -/
theorem forbidden (g : Group) (h : good g=true) (y : Nat) (bit : g.bits.testBit y=true) :
    ∃ j : Catalogue.Id, ReducedExcluded.excluded j=true ∧
      Embeds (model (Catalogue.sites j) (Catalogue.codes j)) (graph (representative g.signature y)) := by
  obtain ⟨c,_,hc,hk,hv⟩ := bit_sound g h y bit
  obtain ⟨hex,contains⟩ := sound c hc
  refine ⟨_,hex,?_⟩
  have changeKey (p : Key) (v : Nat) (ep : key c=p) (ev : value c=v) :
      Embeds (model (Catalogue.sites (ProfileRules.modelId c.word))
        (Catalogue.codes (ProfileRules.modelId c.word))) (graph (representative p v)) := by
    cases ep
    cases ev
    exact compose contains (embeds_representative c)
  exact changeKey _ _ hk hv

end Erdos132.Coverage.ProjectionRepresentative
#print axioms Erdos132.Coverage.ProjectionRepresentative.embeds_representative
#print axioms Erdos132.Coverage.ProjectionRepresentative.forbidden
