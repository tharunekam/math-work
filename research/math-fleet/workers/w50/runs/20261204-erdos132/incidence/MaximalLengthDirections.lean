import PinnedIncidences
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace Erdos132.MaximalLengthDirections

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.PinnedIncidences (neighbors deg column twice_multiplicity)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- Each neighbor can be charged to a distinct direction at its fixed site. -/
theorem count_of_injections {κ : Type*} (A : Finset Plane) (d : ℝ) (I : Finset κ)
    (pin : ∀ x ∈ A, ∃ f : ↥(neighbors A x d) → ↥I, Function.Injective f) :
    2*pairMultiplicity A d ≤ I.card*A.card := by
  classical
  have bound (x : Plane) (hx : x ∈ A) : deg A x d ≤ I.card := by
    obtain ⟨f,hf⟩ := pin x hx
    simpa only [Fintype.card_coe,deg] using Fintype.card_le_of_injective f hf
  calc
    2*pairMultiplicity A d = ∑ x ∈ A, deg A x d := ((column A d).trans (twice_multiplicity A d)).symm
    _ ≤ ∑ _x ∈ A, I.card := sum_le_sum bound
    _ = _ := by simp [Nat.mul_comm]

theorem count_of_tags {κ : Type*} (A : Finset Plane) (d : ℝ) (I : Finset κ) (tag : Plane → Plane → κ)
    (covers : ∀ x ∈ A, ∀ y ∈ neighbors A x d, tag x y ∈ I)
    (unique : ∀ x ∈ A, ∀ y ∈ neighbors A x d, ∀ z ∈ neighbors A x d, tag x y = tag x z → y = z) :
    2*pairMultiplicity A d ≤ I.card*A.card := by
  apply count_of_injections
  intro x hx
  refine ⟨fun y => ⟨tag x y, covers x hx y y.property⟩, ?_⟩
  intro y z equal
  exact Subtype.ext (unique x hx y y.property z z.property (congrArg Subtype.val equal))

/-- Equal-length real multiples of a common direction agree up to sign.
This also covers zero displacement and a zero representative. -/
theorem equal_or_opposite (v u w : Plane) (hu : ∃ a : ℝ, u = a • v)
    (hw : ∃ b : ℝ, w = b • v) (same : ‖w‖ = ‖u‖) : w = u ∨ w = -u := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hw
  by_cases zero : v = 0
  · simp [zero]
  have scaled : abs b * ‖v‖ = abs a * ‖v‖ := by simpa only [norm_smul,Real.norm_eq_abs] using same
  have modulus : |b| = |a| := mul_right_cancel₀ (norm_ne_zero_iff.mpr zero) scaled
  rcases abs_eq_abs.mp modulus with eq | eq
  · exact Or.inl (by rw [eq])
  · exact Or.inr (by rw [eq,neg_smul])

/-- Opposite radius-d displacements give an endpoint pair at distance 2d. -/
theorem opposite_distance (x y z : Plane) (d : ℝ) (length : dist x y = d)
    (opposite : z-x = -(y-x)) : dist y z = 2*d := by
  have diameter : y-z = (2 : ℝ) • (y-x) := calc
    _ = (y-x)-(z-x) := by abel
    _ = (2 : ℝ) • (y-x) := by rw [opposite,sub_neg_eq_add,two_smul]
  calc
    dist y z = ‖y-z‖ := dist_eq_norm _ _
    _ = ‖(2 : ℝ) • (y-x)‖ := congrArg norm diameter
    _ = 2 * ‖y-x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    _ = 2*d := by rw [← dist_eq_norm,dist_comm y x,length]

/-- A common direction either gives the same endpoint or a pair at distance 2d. -/
theorem endpoint_alternatives (x y z v : Plane) (d : ℝ) (hy : dist x y = d) (hz : dist x z = d)
    (lineY : ∃ a : ℝ, y-x = a • v) (lineZ : ∃ b : ℝ, z-x = b • v) :
    y = z ∨ (z-x = -(y-x) ∧ dist y z = 2*d) := by
  have ny : ‖y-x‖ = d := by rw [← dist_eq_norm,dist_comm y x,hy]
  have nz : ‖z-x‖ = d := by rw [← dist_eq_norm,dist_comm z x,hz]
  rcases equal_or_opposite v (y-x) (z-x) lineY lineZ (nz.trans ny.symm) with same | opposed
  · left
    have eq := congrArg (fun v : Plane => v+x) same.symm
    simpa only [sub_add_cancel] using eq
  · exact Or.inr ⟨opposed,opposite_distance x y z d hy opposed⟩

/-- In each permitted direction, no site has two opposite neighbors at the
given length. This gives one incidence per site and direction. -/
theorem no_opposites {κ : Type*} (A : Finset Plane) (d : ℝ) (I : Finset κ) (v : κ → Plane)
    (covers : ∀ x ∈ A, ∀ y ∈ neighbors A x d, ∃ i ∈ I, ∃ a : ℝ, y-x = a • v i)
    (avoid : ∀ x ∈ A, ∀ y ∈ neighbors A x d, ∀ z ∈ neighbors A x d, ∀ i ∈ I,
      (∃ a : ℝ, y-x = a • v i) → (∃ b : ℝ, z-x = b • v i) → z-x ≠ -(y-x)) :
    2*pairMultiplicity A d ≤ I.card*A.card := by
  classical
  apply count_of_injections
  intro x hx
  let label (y : ↥(neighbors A x d)) := Classical.choose (covers x hx y y.property)
  have spec (y : ↥(neighbors A x d)) : label y ∈ I ∧ ∃ c : ℝ, (y:Plane)-x = c • v (label y) :=
    Classical.choose_spec (covers x hx y y.property)
  refine ⟨fun y => ⟨label y,(spec y).1⟩, ?_⟩
  intro y z tagged
  have eqTag : label y = label z := congrArg Subtype.val tagged
  obtain ⟨a,ya⟩ := (spec y).2
  obtain ⟨b,zb⟩ := (spec z).2
  rw [← eqTag] at zb
  have ly : dist x y = d := (mem_filter.mp y.property).2
  have lz : dist x z = d := (mem_filter.mp z.property).2
  apply Subtype.ext
  rcases endpoint_alternatives x y z (v (label y)) d ly lz ⟨a,ya⟩ ⟨b,zb⟩ with same | ⟨opp,_⟩
  · exact same
  · exact False.elim (avoid x hx y y.property z z.property (label y) (spec y).1 ⟨a,ya⟩ ⟨b,zb⟩ opp)

/-- Edges of the maximum length in a union of k ordinary directions can be
charged at both endpoints without repeating a direction at any site. -/
theorem maximum_in_union {κ : Type*} (A : Finset Plane) (d : ℝ) (positive : 0 < d)
    (I : Finset κ) (v : κ → Plane)
    (covers : ∀ x ∈ A, ∀ y ∈ neighbors A x d, ∃ i ∈ I, ∃ a : ℝ, y-x = a • v i)
    (maximal : ∀ y ∈ A, ∀ z ∈ A, ∀ i ∈ I,
      (∃ b : ℝ, z-y = b • v i) → dist y z ≤ d) :
    2*pairMultiplicity A d ≤ I.card*A.card := by
  apply no_opposites A d I v covers
  intro x hx y hy z hz i hi lineY lineZ opposed
  obtain ⟨a,ya⟩ := lineY
  obtain ⟨b,zb⟩ := lineZ
  have inY : y ∈ A := mem_of_mem_erase (mem_filter.mp hy).1
  have inZ : z ∈ A := mem_of_mem_erase (mem_filter.mp hz).1
  have twice := opposite_distance x y z d (mem_filter.mp hy).2 opposed
  have along : z-y = (b-a) • v i := calc
    _ = (z-x)-(y-x) := by abel
    _ = _ := by rw [zb,ya,sub_smul]
  have upper := maximal y inY z inZ i hi ⟨b-a,along⟩
  linarith

end Erdos132.MaximalLengthDirections
#print axioms Erdos132.MaximalLengthDirections.count_of_injections
#print axioms Erdos132.MaximalLengthDirections.count_of_tags
#print axioms Erdos132.MaximalLengthDirections.equal_or_opposite
#print axioms Erdos132.MaximalLengthDirections.opposite_distance
#print axioms Erdos132.MaximalLengthDirections.endpoint_alternatives
#print axioms Erdos132.MaximalLengthDirections.no_opposites
#print axioms Erdos132.MaximalLengthDirections.maximum_in_union
