import AllProfileMaps
import MergeCatalogueRegions

/-! Only the first nine sites of a sparse parity have to be classified to lift the original lower bound to 25. -/
namespace Green17Projected.Registry
open Green17Embed12 Green17Embed12.Catalogue

def FrontNineComplete : Prop :=
  ∀g : Nat → Bool,Local g → Green17Embed12.Catalogue.population g 139=12 → g 138=false →
    (∃i : Nat,i<9 ∧ g i=true) → ∃p∈profiles,Identifies g p

theorem twenty_five_from_front (groups : AllBuckets) (classifies : FrontNineComplete)
    (f : Nat → Bool) (m : Coloring f) (endEven : f 276=false) (endOdd : f 277=false)
    (evenFloor : 12≤Green17Embed12.Catalogue.population (half f 0) 139)
    (oddFloor : 12≤Green17Embed12.Catalogue.population (half f 1) 139) :
    25≤Green17Embed12.Catalogue.population f 278 := by
  by_contra tiny
  have eqn:=pair_count f 139
  change Green17Embed12.Catalogue.population f 278=
    Green17Embed12.Catalogue.population (half f 0) 139+Green17Embed12.Catalogue.population (half f 1) 139 at eqn
  obtain ⟨j,jb,hit⟩:=m.hit 0 1 (by decide) (by decide)
  have bit : f j=true := by simpa using hit
  have small : j/2<9 := by omega
  by_cases even : j%2=0
  · have h : half f 0 (j/2)=true := by
      change f (2*(j/2)+0)=true
      simpa only [show 2*(j/2)+0=j by omega] using bit
    obtain ⟨p,inside,shape⟩:=classifies (half f 0) (half_local f m 0 (by decide))
      (by omega) endEven ⟨j/2,small,h⟩
    exact (every_shape groups _ inside).1 f m
      (by simpa only [Pinned,Identifies,half,Nat.add_zero] using shape)
  · have h : half f 1 (j/2)=true := by
      change f (2*(j/2)+1)=true
      simpa only [show 2*(j/2)+1=j by omega] using bit
    obtain ⟨p,inside,shape⟩:=classifies (half f 1) (half_local f m 1 (by decide))
      (by omega) endOdd ⟨j/2,small,h⟩
    apply (every_shape groups _ inside).2 (reflect f) (reflect_model f m)
    apply mirror_pinned
    intro i fit
    simpa only [mirror_mem p i fit,half] using shape i fit

#print axioms twenty_five_from_front
end Green17Projected.Registry
