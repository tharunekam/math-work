import CompactCloudTriple
import SixObserverClique

namespace Erdos132.SmallThirteen
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SevenPinGeometry (Cloud CompactPairRoot observerWord)
open Erdos132.PackedSubword (Realizes)

structure Certified (w : Nat) where
  geometry : CompactPairRoot w
  cut : Nat → Nat → Nat → Bool
  sound : ∀a b c ab ac bc, cut a b c=true →
    geometry.graph.edge a b=some ab → geometry.graph.edge a c=some ac → geometry.graph.edge b c=some bc →
    ¬Realizes 10 5 (observerWord 10 w a b c ab ac bc)
  complete : escape geometry.graph cut 6 []=true

def preceding (j : Fin 6) : List (Fin 6) :=
  (List.finRange 6).filter (fun i=>decide (i<j))

theorem Certified.no_ordered_six {A w} (z : Certified w) (c : Cloud A w) (size : 11≤A.card)
    (points : Fin 6 → Plane) (inside : ∀j,points j∈A\c.pins)
    (ascending : StrictMono (fun j=>c.raw (points j))) : False := by
  let key:=fun i=>c.raw (points i)
  have entry (i : Fin 6) : key i∈z.geometry.graph.stars:=z.geometry.cloud_star c size (inside i)
  have arc {i j : Fin 6} (ij : i<j) :
      z.geometry.graph.edge (key i) (key j)=some (c.label (points i) (points j)).val :=
    z.geometry.cloud_pair c size (inside _) (inside _) (ascending ij)
  have admissible (i : Fin 6) : extendable z.geometry.graph z.cut ((preceding i).map key) (key i)=true := by
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ha
    have ji : j<i:=of_decide_eq_true (List.mem_filter.mp hj).2
    have lower : decide (key j<key i)=true:=decide_eq_true (ascending ji)
    have edge := arc ji
    simp only [lower,edge,Option.isSome_some,Bool.true_and]
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hb
    have ki : k<i:=of_decide_eq_true (List.mem_filter.mp hk).2
    by_cases jk : key j<key k
    · have ord : j<k := by
        by_contra reversed
        have le:=ascending.monotone (le_of_not_gt reversed)
        exact (not_lt_of_ge le) jk
      have live:=c.triple size (inside j) (inside k) (inside i) jk (ascending ki)
      have allow : z.cut (key j) (key k) (key i)=false := by
        cases blocked : z.cut (key j) (key k) (key i) with
        | false => rfl
        | true => exact False.elim (z.sound _ _ _ _ _ _ blocked (arc ord) (arc ji) (arc ki) live)
      simp [allow]
    · simp [jk]
  have h0:=descend z.complete (entry 0) (admissible 0)
  have h1:=descend h0 (entry 1) (admissible 1)
  have h2:=descend h1 (entry 2) (admissible 2)
  have h3:=descend h2 (entry 3) (admissible 3)
  have h4:=descend h3 (entry 4) (admissible 4)
  have h5:=descend h4 (entry 5) (admissible 5)
  cases h5

theorem Certified.thirteen_impossible {A w} (z : Certified w) (c : Cloud A w) (size : A.card=13)
    (few : (spectrum c.pins).card≤4) : False := by
  classical
  let T:=A\c.pins
  have count : T.card=6 := by change (A\c.pins).card=6;rw [card_sdiff_of_subset c.pins_inside,size,c.seven]
  let enum : ↥T ≃ Fin 6:=Finset.equivFinOfCardEq count
  let points : Fin 6 ↪ Plane:=⟨fun i=>(enum.symm i).val,Subtype.val_injective.comp enum.symm.injective⟩
  have inside (i : Fin 6) : points i∈A\c.pins:=(enum.symm i).property
  have unique : Function.Injective (fun i=>c.raw (points i)) := by
    intro i j equal
    exact points.injective (c.codes_injective (by omega) few (inside i) (inside j) equal)
  obtain ⟨e,sorted⟩:=Erdos132.PhysicalSixSpokes.sorted_labels _ unique
  exact z.no_ordered_six c (by omega) (fun j=>points (e j)) (fun _=>inside _) sorted

end Erdos132.SmallThirteen
#print axioms Erdos132.SmallThirteen.Certified.no_ordered_six
#print axioms Erdos132.SmallThirteen.Certified.thirteen_impossible
