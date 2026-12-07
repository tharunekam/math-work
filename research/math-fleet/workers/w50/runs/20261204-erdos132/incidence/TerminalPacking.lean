import TerminalCircleCover
import Mathlib.Tactic.Ring

namespace Erdos132.TerminalPacking
open Finset EuclideanGeometry Erdos132.CircleIncidence Erdos132.TerminalCircleCover
open scoped Classical

private theorem count_cover (S : Finset Plane) (F : Finset (Sphere Plane)) (k : ℕ)
    (cover : ∀ x ∈ S, ∃ C ∈ F, x ∈ C) (limited : ∀ C ∈ F, (sitesOn S C).card≤k) :
    S.card≤F.card*k := by
  classical
  calc
    S.card ≤ (F.biUnion (sitesOn S)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨C,hC,on⟩ := cover x hx
      exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨hx,on⟩⟩
    _ ≤ ∑ C ∈ F, (sitesOn S C).card := card_biUnion_le
    _ ≤ ∑ _C ∈ F, k := sum_le_sum limited
    _ = F.card*k := by simp

/-- An original circle has few original sites when every multiplicative
annulus contains few lengths. Its own diameter provides the second cover. -/
theorem on_circle (A : Finset Plane) (C : Sphere Plane) (positive : 0<C.radius) :
    (sitesOn A C).card≤4*count A := by
  classical
  let S := sitesOn A C
  by_cases small : S.card≤1
  · change S.card≤4*((TerminalAnnulus.terminals (spectrum A)).card+1)
    omega
  have sub : S ⊆ A := filter_subset _ _
  obtain ⟨F,origin,covers,size⟩ := diameter_cover A S sub (by omega)
  have limited (B : Sphere Plane) (hb : B ∈ F) : (sitesOn S B).card≤2 := by
    have centerOn : B.center ∈ C := (mem_filter.mp (origin B hb).1).2
    have different : C≠B := by
      intro equal
      have same : B.center=C.center := (congrArg Sphere.center equal).symm
      have length := mem_sphere.mp centerOn
      rw [same,dist_self] at length
      linarith
    apply le_trans ?_ (overlap_le_two A different)
    apply card_le_card
    intro x hx
    obtain ⟨hS,onB⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨hS,mem_filter.mpr ⟨sub hS,onB⟩⟩
  change S.card≤_
  have bound := count_cover S F 2 covers limited
  omega

/-- A covering by any L positive-radius circles gives a linear bound in L
and the number of terminal lengths. The circles may have different centers. -/
theorem covered_by_circles (A : Finset Plane) (F : Finset (Sphere Plane))
    (positive : ∀ C ∈ F, 0<C.radius) (cover : ∀ x ∈ A, ∃ C ∈ F, x ∈ C) :
    A.card≤F.card*(4*count A) :=
  count_cover A F _ cover (fun C hC => on_circle A C (positive C hC))

/-- The largest circle occupancy gives a second bound at the global diameter. -/
theorem by_occupancy (A : Finset Plane) (big : 1<A.card) (M : ℕ)
    (limited : ∀ C : Sphere Plane, 0<C.radius → (sitesOn A C).card≤M) :
    A.card≤(2*count A)*M := by
  obtain ⟨F,origin,cover,size⟩ := diameter_cover A A Subset.rfl big
  exact (count_cover A F M cover (fun C hC => limited C (origin C hC).2)).trans
    (Nat.mul_le_mul_right M size)

/-- Every finite nonempty planar set has at least sqrt(n/8)−1 distinct
positive distances whose doubles fail to occur. -/
theorem cardinal (A : Finset Plane) : A.card≤8*(count A)^2 := by
  classical
  by_cases small : A.card≤1
  · have pos : 0<count A := by unfold count; omega
    have p : 0<(count A)^2 := pow_pos pos 2
    omega
  obtain ⟨F,origin,covers,size⟩ := diameter_cover A A (Subset.rfl) (by omega)
  have bound := count_cover A F (4*count A) covers (fun C hC => on_circle A C (origin C hC).2)
  calc
    A.card ≤ F.card*(4*count A) := bound
    _ ≤ (2*count A)*(4*count A) := Nat.mul_le_mul_right _ size
    _ = 8*(count A)^2 := by ring

end Erdos132.TerminalPacking

#print axioms Erdos132.TerminalPacking.on_circle
#print axioms Erdos132.TerminalPacking.covered_by_circles
#print axioms Erdos132.TerminalPacking.by_occupancy
#print axioms Erdos132.TerminalPacking.cardinal
