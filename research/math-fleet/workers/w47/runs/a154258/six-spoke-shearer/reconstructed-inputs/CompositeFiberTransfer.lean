import Mathlib

namespace A154258.CompositeFibers

theorem map_injective_of_unit_discriminant {R K : Type*} [CommRing R] [DecidableEq R]
    [CommRing K] [Nontrivial K] (f : R →+* K) (V : Finset R)
    (unit : IsUnit (∏ a ∈ V, ∏ b ∈ V.erase a, (a-b))) :
    Set.InjOn f (V : Set R) := by
  intro a ha b hb eqab
  by_contra hne
  have pair : IsUnit (a-b) :=
    IsUnit.prod_iff.mp (IsUnit.prod_iff.mp unit a ha) b
      (Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩)
  have mapped : IsUnit (f (a-b)) := pair.map f
  rw [map_sub, eqab, sub_self] at mapped
  exact not_isUnit_zero mapped

theorem signed_differences_reflect {R K : Type*} [CommRing R] [DecidableEq R]
    [Field K] (f : R →+* K) (D : Finset R) (zero_mem : 0 ∈ D) (two : (2:K) ≠ 0)
    (signs : ∀ a ∈ D, ∀ b ∈ D, a^2 = b^2 → a = b ∨ a = -b)
    (separated : Set.InjOn f ((D.image fun x => x^2) : Set R)) :
    Set.InjOn f (D : Set R) := by
  intro a ha b hb h
  have sq_reflect (v w : R) (hv : v ∈ D) (hw : w ∈ D) (e : f v = f w) :
      v^2 = w^2 := by
    apply separated (Finset.mem_image_of_mem (fun x : R => x^2) hv)
      (Finset.mem_image_of_mem (fun x : R => x^2) hw)
    simpa only [map_pow] using congrArg (fun x : K => x^2) e
  rcases signs a ha b hb (sq_reflect a b ha hb h) with eq | neg
  · exact eq
  · have opp : -(f b) = f b := by simpa only [neg, map_neg] using h
    have prod : (2:K) * f b = 0 := by linear_combination -opp
    have bz : f b = f 0 := by rw [map_zero]; exact (mul_eq_zero.mp prod).resolve_left two
    have bzero : b = 0 := by
      rcases signs b hb 0 zero_mem (sq_reflect b 0 hb zero_mem bz) with h0 | h0
      · exact h0
      · simpa using h0
    simpa only [bzero, neg_zero] using neg

theorem sum_equality_iff {ι R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (D : Set R) (reflect : Set.InjOn f D) (x y : ι → R)
    (dx : ∀ i j, x i - x j ∈ D) (dy : ∀ i j, y i - y j ∈ D) (i j : ι) :
    f (x i + y i) = f (x j + y j) ↔ x i + y i = x j + y j := by
  constructor
  · intro e
    rw [map_add, map_add] at e
    have t : f (x i - x j) = f (y j - y i) := by
      rw [map_sub, map_sub]
      linear_combination e
    have d := reflect (dx i j) (dy j i) t
    linear_combination d
  · exact congrArg f

theorem equal_fiber_counts {ι R K : Type*} [CommRing R] [DecidableEq R]
    [CommRing K] [DecidableEq K] (f : R →+* K) (D : Set R)
    (reflect : Set.InjOn f D) (x y : ι → R) (dx : ∀ i j, x i - x j ∈ D)
    (dy : ∀ i j, y i - y j ∈ D) (grid : Finset ι) (j : ι) :
    (grid.filter fun i => f (x i + y i) = f (x j + y j)).card =
      (grid.filter fun i => x i + y i = x j + y j).card := by
  have h : (grid.filter fun i => f (x i + y i) = f (x j + y j)) =
      (grid.filter fun i => x i + y i = x j + y j) := by
    ext i
    simp only [Finset.mem_filter, sum_equality_iff f D reflect x y dx dy]
  exact congrArg Finset.card h

end A154258.CompositeFibers
