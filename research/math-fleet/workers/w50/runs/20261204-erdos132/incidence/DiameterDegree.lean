import PinnedIncidences
import DiameterCount

namespace Erdos132.DiameterDegree

open Finset Erdos132.PinnedIncidences
open Erdos132.CircleIncidence (Plane)
open scoped Classical

/-- Each positive-degree site costs two units, except for one unit saved
at a leaf; each site of degree at least three costs at least one extra. -/
private theorem degree_mass {α : Type*} (A : Finset α) (d : α → ℕ) :
    2 * (A.filter (fun x => 0 < d x)).card + (A.filter (fun x => 2 < d x)).card ≤
      (∑ x ∈ A, d x) + (A.filter (fun x => d x = 1)).card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    by_cases hz : 0 < d x <;> by_cases hi : 2 < d x <;> by_cases lo : d x = 1 <;>
      simp [Finset.filter_insert, hx, hz, hi, lo] <;> omega

/-- Hopf--Pannwitz on the nonisolated sites, whose diameter edges are
exactly the diameter edges of the original set. -/
theorem supported_degree_sum (A : Finset Plane) (D : ℝ)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    (∑ x ∈ A, deg A x D) ≤ 2 * (A.filter (fun x => 0 < deg A x D)).card := by
  classical
  by_cases pos : 0 < D
  · let S := A.filter (fun x => 0 < deg A x D)
    have sub : S ⊆ A := filter_subset _ _
    have endpoint {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
        (edge : dist x y = D) : y ∈ S := by
      apply mem_filter.mpr
      refine ⟨hy, ?_⟩
      change 0 < ((A.erase y).filter (fun z => dist y z = D)).card
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨ne, hx⟩,
        (dist_comm y x).trans edge⟩⟩
    have same (x : Plane) (hx : x ∈ S) : deg S x D = deg A x D := by
      unfold deg neighbors
      apply congrArg Finset.card
      ext y
      constructor
      · intro mem
        obtain ⟨inside, edge⟩ := mem_filter.mp mem
        obtain ⟨ne, hy⟩ := mem_erase.mp inside
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne, sub hy⟩, edge⟩
      · intro mem
        obtain ⟨inside, edge⟩ := mem_filter.mp mem
        obtain ⟨ne, hy⟩ := mem_erase.mp inside
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne, endpoint (sub hx) hy ne.symm edge⟩, edge⟩
    have restrict : (∑ x ∈ S, deg A x D) = ∑ x ∈ A, deg A x D := by
      apply sum_subset sub
      intro x hx outside
      by_contra nonzero
      exact outside (mem_filter.mpr ⟨hx, Nat.pos_of_ne_zero nonzero⟩)
    calc
      (∑ x ∈ A, deg A x D) = ∑ x ∈ S, deg A x D := restrict.symm
      _ = ∑ x ∈ S, deg S x D := sum_congr rfl (fun x hx => (same x hx).symm)
      _ = (edges S D).card := column S D
      _ ≤ 2 * S.card := Erdos132.DiameterArc.diameter_edges S D pos
        (fun x hx y hy => upper x (sub hx) y (sub hy))
  · have zero (x : Plane) : deg A x D = 0 := by
      unfold deg neighbors
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨inside, edge⟩ := mem_filter.mp hy
      have ne : x ≠ y := (mem_erase.mp inside).1.symm
      exact pos (edge ▸ dist_pos.mpr ne)
    simp [zero]

theorem high_le_leaves (A : Finset Plane) (D : ℝ)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    (A.filter (fun x => 2 < deg A x D)).card ≤ (A.filter (fun x => deg A x D = 1)).card := by
  have mass := degree_mass A (fun x => deg A x D)
  have upperSum := supported_degree_sum A D upper
  omega

/-- At most half the sites have at least three diameter neighbors. This
includes the empty set and singleton and does not require positive diameter. -/
theorem twice_high_le_card (A : Finset Plane) (D : ℝ)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) :
    2 * (A.filter (fun x => 2 < deg A x D)).card ≤ A.card := by
  classical
  let H := A.filter (fun x => 2 < deg A x D)
  let L := A.filter (fun x => deg A x D = 1)
  have less : H.card ≤ L.card := high_le_leaves A D upper
  have separate : Disjoint H L := by
    apply disjoint_left.mpr
    intro x hx hy
    have big : 2 < deg A x D := (mem_filter.mp hx).2
    have leaf : deg A x D = 1 := (mem_filter.mp hy).2
    omega
  have inside : H ∪ L ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have total : H.card + L.card ≤ A.card := by
    rw [← card_union_of_disjoint separate]
    exact card_le_card inside
  change 2 * H.card ≤ A.card
  omega

end Erdos132.DiameterDegree
#print axioms Erdos132.DiameterDegree.supported_degree_sum
#print axioms Erdos132.DiameterDegree.high_le_leaves
#print axioms Erdos132.DiameterDegree.twice_high_le_card
