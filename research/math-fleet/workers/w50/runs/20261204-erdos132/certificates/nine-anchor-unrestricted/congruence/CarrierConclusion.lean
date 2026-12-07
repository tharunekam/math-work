import CarrierPositiveGeometry
import CarrierScanA184P124
import CarrierScanA184P116
import CarrierScanA0P215
import CarrierJointExclusion

namespace Erdos132.EuclideanCarrier.ComplexModel

open Finset
open Erdos132.TriangularWordModels (Model)
open Erdos132.TriangularWordCatalogue
open Erdos132.EuclideanCarrier.Positive.Data
open Erdos132.EuclideanCarrier.Data
open scoped Classical

def Catalogue (T : Finset ℂ) (rareOnly : Bool) : Prop :=
  ∀ g∈groups,∀ m∈g,(rareOnly=true → m.rare=3) → Contains T m.points

theorem full_upper : Catalogue (sites allHost coord) false := by
  intro g member m hm h
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact positive_member full00 hm h
  · exact positive_member full01 hm h
  · exact positive_member full02 hm h
  · exact positive_member full03 hm h
  · exact positive_member full04 hm h
  · exact positive_member full05 hm h
  · exact positive_member full06 hm h
  · exact positive_member full07 hm h
  · exact positive_member full08 hm h
  · exact positive_member full09 hm h
  · exact positive_member full10 hm h
  · exact positive_member full11 hm h
  · exact positive_member full12 hm h
  · exact positive_member full13 hm h
  · exact positive_member full14 hm h
  · exact positive_member full15 hm h
  · exact positive_member full16 hm h
  · exact positive_member full17 hm h
  · exact positive_member full18 hm h
  · exact positive_member full19 hm h
  · exact positive_member full20 hm h
  · exact positive_member full21 hm h
  · exact positive_member full22 hm h
  · exact positive_member full23 hm h
  · exact positive_member full24 hm h
  · exact positive_member full25 hm h
  · exact positive_member full26 hm h

theorem extremal_upper : Catalogue (sites extremalHost coord) true := by
  intro g member m hm h
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact positive_member extremal00 hm h
  · exact positive_member extremal01 hm h
  · exact positive_member extremal02 hm h
  · exact positive_member extremal03 hm h
  · exact positive_member extremal04 hm h
  · exact positive_member extremal05 hm h
  · exact positive_member extremal06 hm h
  · exact positive_member extremal07 hm h
  · exact positive_member extremal08 hm h
  · exact positive_member extremal09 hm h
  · exact positive_member extremal10 hm h
  · exact positive_member extremal11 hm h
  · exact positive_member extremal12 hm h
  · exact positive_member extremal13 hm h
  · exact positive_member extremal14 hm h
  · exact positive_member extremal15 hm h
  · exact positive_member extremal16 hm h
  · exact positive_member extremal17 hm h
  · exact positive_member extremal18 hm h
  · exact positive_member extremal19 hm h
  · exact positive_member extremal20 hm h
  · exact positive_member extremal21 hm h
  · exact positive_member extremal22 hm h
  · exact positive_member extremal23 hm h
  · exact positive_member extremal24 hm h
  · exact positive_member extremal25 hm h
  · exact positive_member extremal26 hm h

private def model0 := group00.getD 0 Positive.emptyModel
private theorem catalog0 : group00∈groups ∧ model0∈group00 := by decide +kernel
private theorem points0 : model0.points=shape0 := rfl

private def model116 := group09.getD 8 Positive.emptyModel
private theorem catalog116 : group09∈groups ∧ model116∈group09 := by decide +kernel
private theorem points116 : model116.points=shape116 := rfl

private def model124 := group10.getD 4 Positive.emptyModel
private theorem catalog124 : group10∈groups ∧ model124∈group10 := by decide +kernel
private theorem points124 : model124.points=shape124 := rfl

private def model184 := group15.getD 3 Positive.emptyModel
private theorem catalog184 : group15∈groups ∧ model184∈group15 := by decide +kernel
private theorem points184 : model184.points=shape184 := rfl

private def model215 := group17.getD 8 Positive.emptyModel
private theorem catalog215 : group17∈groups ∧ model215∈group17 := by decide +kernel
private theorem points215 : model215.points=shape215 := rfl

theorem full_lower {T : Finset ℂ} (all : Catalogue T false) : 20≤T.card := by
  have obtainShape {g : List Model} {m : Model} (h : g∈groups ∧ m∈g) : Contains T m.points :=
    all g h.1 m h.2 (fun h => by contradiction)
  apply lower_twenty shape184 shape124 shape116 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) moves124 moves116 A184P124.complete_scan A184P116.complete_scan Joint.all_joint T
  · exact points184 ▸ obtainShape catalog184
  · exact points124 ▸ obtainShape catalog124
  · exact points116 ▸ obtainShape catalog116

theorem extremal_lower {T : Finset ℂ} (all : Catalogue T true) : 17≤T.card := by
  have obtainShape {g : List Model} {m : Model} (h : g∈groups ∧ m∈g) (r : m.rare=3) : Contains T m.points :=
    all g h.1 m h.2 (fun _ => r)
  apply lower_seventeen shape0 shape215 (by decide) (by decide) (by decide) (by decide)
    A0P215.complete_scan T
  · exact points0 ▸ obtainShape catalog0 (by decide)
  · exact points215 ▸ obtainShape catalog215 (by decide)

theorem exact_twenty : IsLeast {n : Nat | ∃ T : Finset ℂ,T.card=n ∧ Catalogue T false} 20 := by
  refine ⟨⟨sites allHost coord,?_,full_upper⟩,?_⟩
  · exact (sites_card allHost cardinalities.1 coord coord_injective).trans cardinalities.2.1
  · rintro n ⟨T,size,mode⟩
    exact size ▸ full_lower mode

theorem exact_seventeen : IsLeast {n : Nat | ∃ T : Finset ℂ,T.card=n ∧ Catalogue T true} 17 := by
  refine ⟨⟨sites extremalHost coord,?_,extremal_upper⟩,?_⟩
  · exact (sites_card extremalHost cardinalities.2.2.1 coord coord_injective).trans cardinalities.2.2.2
  · rintro n ⟨T,size,mode⟩
    exact size ▸ extremal_lower mode

end Erdos132.EuclideanCarrier.ComplexModel
#print axioms Erdos132.EuclideanCarrier.ComplexModel.full_upper
#print axioms Erdos132.EuclideanCarrier.ComplexModel.extremal_upper
#print axioms Erdos132.EuclideanCarrier.ComplexModel.full_lower
#print axioms Erdos132.EuclideanCarrier.ComplexModel.extremal_lower
#print axioms Erdos132.EuclideanCarrier.ComplexModel.exact_twenty
#print axioms Erdos132.EuclideanCarrier.ComplexModel.exact_seventeen
