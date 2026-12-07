import CollinearRare
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Erdos132.TwelveSingleton
open Finset
open scoped Classical
abbrev Site := EuclideanSpace ℝ (Fin 2)

/-- The common sites of two identical lists of distances from distinct points
lie on their perpendicular bisector, a line in the real plane. -/
theorem collinear_of_equal_profiles {A : Finset Site} {u v : Site} (distinct : u ≠ v)
    (same : ∀ x ∈ A, dist u x = dist v x) : Collinear ℝ (A : Set Site) := by
  classical
  letI : Fact (Module.finrank ℝ Site = 1 + 1) := ⟨by simp [Site]⟩
  let H := AffineSubspace.perpBisector u v
  have subset : (A : Set Site) ⊆ (H : Set Site) :=
    fun x hx => AffineSubspace.mem_perpBisector_iff_dist_eq'.mpr (same x hx)
  have small : Module.finrank ℝ (vectorSpan ℝ (H : Set Site)) = 1 := by
    rw [← AffineSubspace.direction_eq_vectorSpan]
    change Module.finrank ℝ (AffineSubspace.perpBisector u v).direction = 1
    rw [AffineSubspace.direction_perpBisector]
    exact Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr distinct.symm)
  apply collinear_iff_finrank_le_one.mpr
  exact (Submodule.finrank_mono (vectorSpan_mono ℝ subset)).trans small.le

/-- Any finite palette containing the internal distances of the common sites
has at least one fewer element than there are sites if both spoke profiles agree. -/
theorem palette_bound_of_equal_profiles {A : Finset Site} {u v : Site} {L : Finset ℝ}
    (distinct : u ≠ v) (same : ∀ x ∈ A, dist u x = dist v x)
    (covers : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b ∈ L) : A.card - 1 ≤ L.card := by
  classical
  have line := collinear_of_equal_profiles distinct same
  have bound := Erdos132.CollinearRare.pred_card_le_rare A line
  rw [Erdos132.CollinearRare.rare_eq_realized A line] at bound
  apply bound.trans (card_le_card ?_)
  rintro d hd
  obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp xy
  exact covers x hx y hy ne

/-- Physical normalization may choose arbitrary names for the five hues.
Equal names give equal real spoke values, which the ten-site bound excludes. -/
theorem ten_profiles_distinct {κ : Type*} (f : Fin 10 ↪ Site) {u v : Site}
    (distinct : u ≠ v) (L : Finset ℝ) (small : L.card ≤ 5)
    (covers : ∀ i j : Fin 10, i ≠ j → dist (f i) (f j) ∈ L)
    (value : κ → ℝ) (p q : Fin 10 → κ)
    (hp : ∀ i, dist u (f i) = value (p i)) (hq : ∀ i, dist v (f i) = value (q i)) :
    p ≠ q := by
  classical
  rintro rfl
  let A := (univ : Finset (Fin 10)).map f
  have size : A.card = 10 := by simp [A]
  have same : ∀ x ∈ A, dist u x = dist v x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (hp i).trans (hq i).symm
  have inner : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b ∈ L := by
    intro a ha b hb ab
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := mem_map.mp hb
    exact covers i j (fun eq => ab (congrArg f eq))
  have count := palette_bound_of_equal_profiles distinct same inner
  omega

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.collinear_of_equal_profiles
#print axioms Erdos132.TwelveSingleton.palette_bound_of_equal_profiles
#print axioms Erdos132.TwelveSingleton.ten_profiles_distinct
