import DodecagonChart
import RegularThirteenEuclidean

namespace Erdos132.DodecagonChart

open Finset
open Erdos132.QuartetShapeCertificate (MapRow source target)
open Erdos132.NineQuartetCensus (Table)
open Erdos132.PlanarGram (Plane)
open Erdos132.RegularThirteenWords (orbit151)
open Erdos132.RegularThirteenPhysical (actualWord coordinates siteIndex)

/-- Chart identification reconstructs the order of the centered dodecagon
from the literal 78 edge tags of its four-point extension. -/
theorem word {d : Table} {w : MapRow} {labels : Nat} (h : Covers d w labels)
    (f : Fin 13 ↪ Plane) (length : Nat → ℝ)
    (realized : ∀ i j : Fin 13,i<j → dist (f i) (f j)=length (d.pair (source w i) (source w j))) :
    ∃ g : Fin 13 ↪ Plane,univ.map g=univ.map f ∧ actualWord orbit151 g (fun t => length (tag labels t)) := by
  classical
  obtain ⟨_,permutation,tags⟩ := h
  let e : Fin 13 ↪ Fin 13 := ⟨target w,fun i j => permutation i j⟩
  let g := e.trans f
  refine ⟨g,?_,?_⟩
  · ext p
    constructor
    · intro mem
      obtain ⟨i,_,eq⟩ := mem_map.mp mem
      exact mem_map.mpr ⟨e i,mem_univ _,eq⟩
    · intro mem
      obtain ⟨i,_,eq⟩ := mem_map.mp mem
      obtain ⟨j,H⟩ := (Finite.surjective_of_injective e.injective) i
      exact mem_map.mpr ⟨j,mem_univ _,(congrArg f H).trans eq⟩
  · intro i j ij
    have sep : target w i ≠ target w j := fun eq => ij.ne (permutation i j eq)
    have eq := congrArg length (tags i j ij)
    change dist (f (target w i)) (f (target w j))=_
    rcases lt_or_gt_of_ne sep with direct | flipped
    · rw [min_eq_left direct.le,max_eq_right direct.le] at eq
      exact (realized _ _ direct).trans eq
    · rw [min_eq_right flipped.le,max_eq_left flipped.le] at eq
      rw [dist_comm]
      exact (realized _ _ flipped).trans eq

/-- In the physical configuration a reindexing yields twelve regular powers
about the actual thirteenth center. -/
theorem rigid {d : Table} {w : MapRow} {labels : Nat} (h : Covers d w labels)
    (f : Fin 13 ↪ Plane) (length : Nat → ℝ)
    (realized : ∀ i j : Fin 13,i<j → dist (f i) (f j)=length (d.pair (source w i) (source w j))) :
    ∃ g : Fin 13 ↪ Plane,univ.map g=univ.map f ∧ ∃ z : ℂ,z^12=1 ∧
      ∀ j<12,coordinates g (siteIndex orbit151 j)-coordinates g (siteIndex orbit151 12)=
        (coordinates g (siteIndex orbit151 0)-coordinates g (siteIndex orbit151 12))*z^j := by
  obtain ⟨g,sites,eq⟩ := word h f length realized
  exact ⟨g,sites,Erdos132.RegularThirteenPhysical.plane151 g _ eq⟩

end Erdos132.DodecagonChart
#print axioms Erdos132.DodecagonChart.word
#print axioms Erdos132.DodecagonChart.rigid
