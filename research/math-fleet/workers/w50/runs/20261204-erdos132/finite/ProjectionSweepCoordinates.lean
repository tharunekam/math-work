import LatticeDirectionCardinality
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

namespace Erdos132.ProjectionSweepCoordinates

open Finset Erdos132.LatticeDirections
open scoped Classical

/-- Coordinates after a rational linear change of frame. Its first coordinate
is the signed line intercept; its second coordinate is the original x. -/
def abscissa (k : ℚ) (p : ℤ × ℤ) : ℚ := intercept (some k) p
def ordinate (p : ℤ × ℤ) : ℚ := (p.1 : ℚ)

/-- Choose a projection axis with pairwise distinct values on the actual sites. -/
theorem separating_abscissa {α : Type*} (A : Finset α) (site : α → ℤ × ℤ)
    (injective : Set.InjOn site (A : Set α)) :
    ∃ k : ℚ, Set.InjOn (fun x => abscissa k (site x)) (A : Set α) := by
  classical
  let forbidden := (dirs A site).image (fun d => d.getD 0)
  obtain ⟨k,hk⟩ := exists_notMem forbidden
  refine ⟨k,?_⟩
  intro x hx y hy eq
  by_contra different
  have ne : site x≠site y := fun h => different (injective hx hy h)
  have identify := eq_slope_of_intercept ne (show intercept (some k) (site x)=intercept (some k) (site y) from eq)
  have present : slope (site x-site y)∈dirs A site :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,different⟩,rfl⟩
  rw [←identify] at present
  exact hk (mem_image.mpr ⟨some k,present,rfl⟩)

def height {α : Type*} (U V : α → ℚ) (t : ℚ) (x : α) : ℚ := V x-t*U x

def meeting {α : Type*} (U V : α → ℚ) (x y : α) : ℚ := (V x-V y)/(U x-U y)

noncomputable def eventTimes {α : Type*} (A : Finset α) (U V : α → ℚ) : Finset ℚ :=
  A.offDiag.image (fun p => meeting U V p.1 p.2)

/-- Difference of the two projected heights on either side of their unique
crossing. This also determines the orientation of their exchange. -/
theorem height_difference {α : Type*} {U V : α → ℚ} {x y : α} (different : U x≠U y) (t : ℚ) :
    height U V t x-height U V t y=(U x-U y)*(meeting U V x y-t) := by
  unfold height meeting
  field_simp [sub_ne_zero.mpr different]
  ring

theorem time_eq_iff {α : Type*} {U V : α → ℚ} {x y : α} (different : U x≠U y) (t : ℚ) :
    meeting U V x y=t ↔ height U V t x=height U V t y := by
  constructor
  · rintro rfl
    apply sub_eq_zero.mp
    rw [height_difference different]
    simp
  · intro tied
    apply sub_eq_zero.mp
    have product := (height_difference different t).symm.trans (sub_eq_zero.mpr tied)
    exact (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr different)

/-- At two distinct event times, two different sites cannot share a horizontal
level in both projections. The two levels need not equal each other. -/
theorem intersection_unique {α : Type*} {A : Finset α} {U V : α → ℚ}
    (injective : Set.InjOn U (A : Set α)) {x y : α} (hx : x∈A) (hy : y∈A)
    {t s : ℚ} (times : t≠s) (first : height U V t x=height U V t y)
    (second : height U V s x=height U V s y) : x=y := by
  by_contra distinct
  have different : U x≠U y := fun eq => distinct (injective hx hy eq)
  exact times (((time_eq_iff different t).mpr first).symm.trans ((time_eq_iff different s).mpr second))

/-- A meeting at time zero has original vertical direction. At nonzero t the
original signed slope is k+1/t. This map is one-to-one over all rational times. -/
def originalDirection (k t : ℚ) : Option ℚ := if t=0 then none else some (k+1/t)

theorem originalDirection_injective (k : ℚ) : Function.Injective (originalDirection k) := by
  intro s t eq
  by_cases hs : s=0
  · subst s
    by_cases ht : t=0
    · exact ht.symm
    · simp [originalDirection,ht] at eq
  · by_cases ht : t=0
    · subst t
      simp [originalDirection,hs] at eq
    · have val : k+1/s=k+1/t := Option.some.inj (by simpa only [originalDirection,if_neg hs,if_neg ht] using eq)
      have h : 1/s=1/t := add_left_cancel val
      simpa [one_div] using h

theorem actual_direction {k t : ℚ} {x y : ℤ × ℤ} (distinct : x≠y)
    (tied : height (abscissa k) ordinate t x=height (abscissa k) ordinate t y) :
    originalDirection k t = slope (x-y) := by
  apply eq_slope_of_intercept distinct
  by_cases ht : t=0
  · subst t
    simpa [height,ordinate,originalDirection,intercept] using tied
  · simp only [originalDirection,if_neg ht,intercept]
    change (x.1:ℚ)-t*((x.2:ℚ)-k*(x.1:ℚ))=(y.1:ℚ)-t*((y.2:ℚ)-k*(y.1:ℚ)) at tied
    field_simp [ht]
    linear_combination -tied

/-- Every time of the projection sweep represents a different original signed
direction. A zero abscissa difference cannot occur for the separated frame. -/
theorem events_le_dirs {α : Type*} (A : Finset α) (site : α → ℤ × ℤ) (k : ℚ)
    (separate : Set.InjOn (fun x => abscissa k (site x)) (A : Set α)) :
    (eventTimes A (fun x => abscissa k (site x)) (fun x => ordinate (site x))).card≤(dirs A site).card := by
  classical
  let U := fun x => abscissa k (site x)
  let V := fun x => ordinate (site x)
  let T := eventTimes A U V
  have subset : T.image (originalDirection k) ⊆ dirs A site := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    obtain ⟨⟨x,y⟩,edge,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
    have different : U x≠U y := fun eq => ne (separate hx hy eq)
    have pos : site x≠site y := fun eq => different (congrArg (abscissa k) eq)
    have tied := (time_eq_iff (V := V) different (meeting U V x y)).mp rfl
    rw [actual_direction pos tied]
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  calc
    T.card = (T.image (originalDirection k)).card := (card_image_of_injective _ (originalDirection_injective k)).symm
    _ ≤ _ := card_le_card subset

end Erdos132.ProjectionSweepCoordinates

#print axioms Erdos132.ProjectionSweepCoordinates.separating_abscissa
#print axioms Erdos132.ProjectionSweepCoordinates.height_difference
#print axioms Erdos132.ProjectionSweepCoordinates.time_eq_iff
#print axioms Erdos132.ProjectionSweepCoordinates.intersection_unique
#print axioms Erdos132.ProjectionSweepCoordinates.originalDirection_injective
#print axioms Erdos132.ProjectionSweepCoordinates.actual_direction
#print axioms Erdos132.ProjectionSweepCoordinates.events_le_dirs
