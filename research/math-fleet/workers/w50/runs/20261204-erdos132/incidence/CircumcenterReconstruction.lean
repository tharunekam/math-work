import CircumcenterPeeling
import PopularCircumcenters

namespace Erdos132.CircumcenterReconstruction

open Finset EuclideanGeometry
open Erdos132.CircleIncidence (Plane sitesOn overlap_le_two)
open Erdos132.PinnedIncidences (deg neighbors)
open Erdos132.PopularCircumcenters (popular centers)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- The three witnesses specify a unique geometric center even if the radius
is not supplied as part of the reconstruction data. -/
theorem unique_center {S : Finset Plane} (three : S.card = 3) {x z : Plane} {r t : ℝ}
    (hx : ∀ y ∈ S, dist y x = r) (hz : ∀ y ∈ S, dist y z = t) : x = z := by
  classical
  by_contra different
  let C : Sphere Plane := ⟨x,r⟩
  let D : Sphere Plane := ⟨z,t⟩
  have ne : C ≠ D := fun h => different (congrArg Sphere.center h)
  have cover : S ⊆ sitesOn S C ∩ sitesOn S D := by
    intro y hy
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hy,mem_sphere.mpr (hx y hy)⟩,
      mem_filter.mpr ⟨hy,mem_sphere.mpr (hz y hy)⟩⟩
  have small := (card_le_card cover).trans (overlap_le_two S ne)
  omega

/-- Closure under centers of circles through any three distinct sites. -/
def Closed (Z : Set Plane) : Prop :=
  ∀ (S : Finset Plane), S.card = 3 → (∀ y ∈ S, y ∈ Z) →
    ∀ (x : Plane) (r : ℝ), (∀ y ∈ S, dist y x = r) → x ∈ Z

private def Witness (A : Finset Plane) (x : Plane) (S : Finset Plane) : Prop :=
  S.card = 3 ∧ x ∉ S ∧ S ⊆ A ∧ ∃ d ∈ popular A, ∀ y ∈ S, dist y x = d

private theorem witness_exists (A : Finset Plane) {x : Plane} (hx : x ∈ centers A (popular A)) :
    ∃ S, Witness A x S := by
  classical
  obtain ⟨_,d,hd,large⟩ := mem_filter.mp hx
  change 2 < (neighbors A x d).card at large
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq (show 3 ≤ (neighbors A x d).card by omega)
  have in_row (y : Plane) (hy : y ∈ S) : y ∈ A.erase x ∧ dist x y = d := mem_filter.mp (sub hy)
  refine ⟨S,size,fun hit => (mem_erase.mp (in_row x hit).1).1 rfl,
    fun y hy => (mem_erase.mp (in_row y hy).1).2,d,hd,?_⟩
  exact fun y hy => (dist_comm y x).trans (in_row y hy).2

/-- A quarter of the popular circumcenters can be erased simultaneously.
Every retained site and the circumcenter operation suffice to recover A. -/
theorem erase_and_recover (A : Finset Plane) :
    ∃ E : Finset Plane, E ⊆ centers A (popular A) ∧ (centers A (popular A)).card ≤ 4*E.card ∧
      ∀ Z : Set Plane, Closed Z → (∀ y ∈ A \ E, y ∈ Z) → ∀ y ∈ A, y ∈ Z := by
  classical
  let T := centers A (popular A)
  let w (x : Plane) : Finset Plane := if hx : x ∈ T then (witness_exists A hx).choose else ∅
  have spec (x : Plane) (hx : x ∈ T) : Witness A x (w x) := by
    simpa only [w, dif_pos hx] using (witness_exists A hx).choose_spec
  obtain ⟨l,nd,inside,cost,order⟩ := CircumcenterPeeling.select T w
    (fun x hx => (spec x hx).1.le) (fun x hx => (spec x hx).2.1)
  have size : l.toFinset.card = l.length := by
    rw [List.card_toFinset, List.dedup_eq_self.mpr nd]
  refine ⟨l.toFinset,fun y hy => inside y (List.mem_toFinset.mp hy),(by simpa only [size] using cost),?_⟩
  intro Z closed seed
  apply CircumcenterPeeling.recover A w l order Z
  · exact fun y hy outside => seed y (mem_sdiff.mpr ⟨hy,fun hit => outside (List.mem_toFinset.mp hit)⟩)
  · intro x hx
    obtain ⟨three,_,sub,d,_,circle⟩ := spec x (inside x hx)
    exact ⟨sub,fun known => closed (w x) three known x d circle⟩

/-- The number of sites reconstructed controls the size of the configuration
in terms of its rare distances. -/
theorem rare_distance_reconstruction (A : Finset Plane) :
    ∃ E : Finset Plane, E ⊆ A ∧ A.card ≤ (2*(rareDistances A).card+1)*(4*E.card+1) ∧
      ∀ Z : Set Plane, Closed Z → (∀ y ∈ A \ E, y ∈ Z) → ∀ y ∈ A, y ∈ Z := by
  obtain ⟨E,within,cost,closed⟩ := erase_and_recover A
  exact ⟨E,within.trans (filter_subset _ _),
    (PopularCircumcenters.size_bound A).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right cost 1)),closed⟩

end Erdos132.CircumcenterReconstruction
#print axioms Erdos132.CircumcenterReconstruction.unique_center
#print axioms Erdos132.CircumcenterReconstruction.erase_and_recover
#print axioms Erdos132.CircumcenterReconstruction.rare_distance_reconstruction
