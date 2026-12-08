import CanonicalMeasuredLabels
import FifteenLatticeCensus
import TwelveAxialMetric

namespace Erdos132.PhysicalLatticeParents

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.SixColourFacets (EuclideanPlane upperPairs colouredClass measured edgeDistance
  measured_eq_multiplicity realized_of_positive_frequency)
open Erdos132.TriangularModels (Point normSq distSq distances)
open Erdos132.SmallSevenLengthModels (catalogue15 facts15)
open Erdos132.TwelveAxial (Coord level put put_distance)

/-- An axial-coordinate realization up to arbitrary Euclidean similarity.
The squared distance scale is positive, and the list enumerates the physical
sites once. -/
structure Realization (A : Finset EuclideanPlane) (xs : List Point) where
  place : Point → EuclideanPlane
  scale : ℝ
  positive : 0 < scale
  unique : (xs.map place).Nodup
  full : ∀ x, x ∈ xs.map place ↔ x ∈ A
  squared : ∀ p q, dist (place p) (place q)^2 = scale*((distSq p q : ℤ):ℝ)

theorem frame_squared (o b c : EuclideanPlane) {L : ℝ}
    (ob : Erdos132.PlanarGram.sqDist o b=L) (oc : Erdos132.PlanarGram.sqDist o c=L)
    (bc : Erdos132.PlanarGram.sqDist b c=L) (p q : Point) :
    dist (put o b c p) (put o b c q)^2 = L*((distSq p q : ℤ):ℝ) := by
  have eq := put_distance o b c ob oc bc p q
  simpa only [Erdos132.PlanarGram.sqDist,level,distSq,normSq,pow_two] using eq

private theorem upper_map {α β : Type} (f : α → β) (xs : List α) :
    upperPairs (xs.map f) = (upperPairs xs).map (fun e => (f e.1,f e.2)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [upperPairs,List.map_map,Function.comp_def,ih]

private theorem all_distances (xs : List Point) :
    distances xs = (upperPairs xs).map (fun e => distSq e.1 e.2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [distances,upperPairs,List.map_map,Function.comp_def,ih]

theorem physical_frequency {A : Finset EuclideanPlane} {xs : List Point}
    (r : Realization A xs) (t : ℤ) (nonneg : 0 ≤ t) :
    (distances xs).count t = pairMultiplicity A (Real.sqrt (r.scale*(t:ℝ))) := by
  classical
  let radius := Real.sqrt (r.scale*(t:ℝ))
  have square : radius^2 = r.scale*(t:ℝ) := by
    exact Real.sq_sqrt (mul_nonneg r.positive.le (by exact_mod_cast nonneg))
  have exactLevel (p q : Point) : dist (r.place p) (r.place q) = radius ↔ distSq p q=t := by
    have obs := r.squared p q
    have nn : 0 ≤ dist (r.place p) (r.place q) := dist_nonneg
    have rad : 0 ≤ radius := Real.sqrt_nonneg _
    constructor
    · intro eq
      rw [eq,square] at obs
      have same := mul_left_cancel₀ r.positive.ne' obs
      exact_mod_cast same.symm
    · intro eq
      rw [eq] at obs
      nlinarith
  rw [all_distances,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← measured_eq_multiplicity A (xs.map r.place) r.unique r.full]
  unfold measured colouredClass
  rw [upper_map,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro e _
  by_cases eq : distSq e.1 e.2=t
  · have yes := (exactLevel e.1 e.2).mpr eq
    simp [Function.comp_def,edgeDistance,eq,yes,radius] at *
  · have no : dist (r.place e.1) (r.place e.2) ≠ radius := fun h => eq ((exactLevel e.1 e.2).mp h)
    simp [Function.comp_def,edgeDistance,eq,no,radius] at *

/-- Every physical image of any of the fifteen listed fifteen-site lattice
parents has a realized distance with at least twenty-seven occurrences. -/
theorem fifteen_parent_has_heavy_length {A : Finset EuclideanPlane} {xs : List Point}
    (listed : xs ∈ catalogue15) (r : Realization A xs) :
    ∃ d ∈ A.offDiag.image (fun e => dist e.1 e.2), 27 ≤ pairMultiplicity A d := by
  classical
  have lower : 27 ≤ (distances xs).count 1 := (facts15 xs listed).2.2.1
  have physical := physical_frequency r 1 (by decide)
  rw [physical] at lower
  exact ⟨_,realized_of_positive_frequency A _ (by omega),lower⟩

end Erdos132.PhysicalLatticeParents

#print axioms Erdos132.PhysicalLatticeParents.frame_squared
#print axioms Erdos132.PhysicalLatticeParents.physical_frequency
#print axioms Erdos132.PhysicalLatticeParents.fifteen_parent_has_heavy_length
