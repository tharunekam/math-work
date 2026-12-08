import ThreeSpokeEndpoint
import ThreeSpokePaletteCharges

namespace Erdos132.ThreeSpokeBatch
open Finset Erdos132.PlanarGram Erdos132.ThreeSpokeProfiles Erdos132.ThreeSpokeRarity
open OMA.S_erdos_132 (pairMultiplicity)

/-- A normalized six-outsider witness forces a rare cross colour in any
ambient finite set whose target edges stay in their valuation cells. -/
theorem subunit_cross_colour {ι : Type*} (A : Finset Plane) (region : Plane→ι)
    (scale : ℝ) (sc : 0<scale) (h : Shape) (o u v : Plane) (X : Fin 6→Plane)
    (xi : Function.Injective X) (child : Fin 6→Fin 3) (surj : Function.Surjective child)
    {l B t : ℝ} (bp : 0<B) (tp : 1<t) (sh : ShapeAt h o u v)
    (spokes : ∀ k:Fin 6, ∀ y∈([o,u,v]:List Plane),
      sqDist (X k) y∈([l,l+B,l+B*t]:List ℝ))
    (internal : ∀k q,k≠q→child k=child q→sqDist (X k) (X q)=1 ∨ sqDist (X k) (X q)=3)
    (external : ∀k q,child k≠child q→sqDist (X k) (X q)∈([l,l+B,l+B*t]:List ℝ))
    (same : ∀x∈A,∀y∈A,scale^2*sqDist x y∈([l,l+B,l+B*t]:List ℝ) → region x=region y)
    (within : ∀x∈A,∀y∈A,x≠y→region x=region y→
      scale^2*sqDist x y∈([1,3,l,l+B,l+B*t]:List ℝ)) :
    ∃ z∈([l,l+B,l+B*t]:List ℝ), z<1 ∧ pairMultiplicity A (Real.sqrt z/scale)≤A.card := by
  rcases two_gap_classification h o u v X xi child surj bp tp sh spokes internal external with
    ⟨lo,mi,hi⟩|⟨lo,mi,hi⟩
  · refine ⟨3/4,by simp only [mi,List.mem_cons]; tauto, by norm_num, rational_charge A region scale sc ?_ ?_⟩
    · intro x hx y hy eq
      apply same x hx y hy
      simp [eq,mi]
    · intro x hx y hy ne cell
      have p := within x hx y hy ne cell
      rw [hi,mi,lo] at p
      exact p
  · refine ⟨(2-Real.sqrt 3)/2,by simp [lo],by have : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num); linarith,quadratic_charge A region scale sc ?_ ?_⟩
    · intro x hx y hy eq
      apply same x hx y hy
      simp [eq,lo]
    · intro x hx y hy ne cell
      have p := within x hx y hy ne cell
      rw [hi,mi,lo] at p
      exact p

theorem rare_cross_colour {ι : Type*} (A : Finset Plane) (region : Plane→ι)
    (scale : ℝ) (sc : 0<scale) (h : Shape) (o u v : Plane) (X : Fin 6→Plane)
    (xi : Function.Injective X) (child : Fin 6→Fin 3) (surj : Function.Surjective child)
    {l B t : ℝ} (bp : 0<B) (tp : 1<t) (sh : ShapeAt h o u v)
    (spokes : ∀ k:Fin 6, ∀ y∈([o,u,v]:List Plane),
      sqDist (X k) y∈([l,l+B,l+B*t]:List ℝ))
    (internal : ∀k q,k≠q→child k=child q→sqDist (X k) (X q)=1 ∨ sqDist (X k) (X q)=3)
    (external : ∀k q,child k≠child q→sqDist (X k) (X q)∈([l,l+B,l+B*t]:List ℝ))
    (same : ∀x∈A,∀y∈A,scale^2*sqDist x y∈([l,l+B,l+B*t]:List ℝ) → region x=region y)
    (within : ∀x∈A,∀y∈A,x≠y→region x=region y→
      scale^2*sqDist x y∈([1,3,l,l+B,l+B*t]:List ℝ)) :
    ∃ z∈([l,l+B,l+B*t]:List ℝ), pairMultiplicity A (Real.sqrt z/scale)≤A.card := by
  obtain ⟨z,hz,_,bound⟩ := subunit_cross_colour A region scale sc h o u v X xi child surj bp tp sh
    spokes internal external same within
  exact ⟨z,hz,bound⟩

#print axioms subunit_cross_colour
#print axioms rare_cross_colour
end Erdos132.ThreeSpokeBatch
