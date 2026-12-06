import ProjectionSweepCoordinates
import LatticeDirectionOccupancy

namespace Erdos132.ProjectionSweepCoordinates

open Finset Erdos132.LatticeDirections
open scoped Classical

theorem event_image {α : Type*} (A : Finset α) (site : α → ℤ × ℤ) (k : ℚ)
    (separate : Set.InjOn (fun x => abscissa k (site x)) (A : Set α)) :
    (eventTimes A (fun x => abscissa k (site x)) (fun x => ordinate (site x))).image
      (originalDirection k) = dirs A site := by
  let U := fun x => abscissa k (site x)
  let V := fun x => ordinate (site x)
  have edge (x y : α) (hx : x∈A) (hy : y∈A) (ne : x≠y) :
      originalDirection k (meeting U V x y) = slope (site x-site y) := by
    have du : U x≠U y := fun h => ne (separate hx hy h)
    have ds : site x≠site y := fun h => du (congrArg (abscissa k) h)
    exact actual_direction ds ((time_eq_iff (V := V) du (meeting U V x y)).mp rfl)
  ext d
  constructor
  · intro h
    obtain ⟨_,ht,rfl⟩ := mem_image.mp h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
    exact mem_image.mpr ⟨(x,y),hxy,(edge x y hx hy ne).symm⟩
  · intro h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
    exact mem_image.mpr ⟨meeting U V x y,mem_image.mpr ⟨(x,y),hxy,rfl⟩,edge x y hx hy ne⟩

theorem events_card {α : Type*} (A : Finset α) (site : α → ℤ × ℤ) (k : ℚ)
    (separate : Set.InjOn (fun x => abscissa k (site x)) (A : Set α)) :
    (eventTimes A (fun x => abscissa k (site x)) (fun x => ordinate (site x))).card =
      (dirs A site).card := by
  rw [←event_image A site k separate,card_image_of_injective _ (originalDirection_injective k)]

def originalLevel (t b : ℚ) : ℚ := if t = 0 then b else -b/t

theorem at_original_level (k t b : ℚ) (x : ℤ × ℤ) :
    height (abscissa k) ordinate t x = b ↔
      intercept (originalDirection k t) x = originalLevel t b := by
  by_cases zero : t=0
  · subst t
    simp [height,ordinate,originalDirection,originalLevel,intercept]
  · simp only [originalDirection,originalLevel,if_neg zero,intercept]
    change (x.1:ℚ)-t*((x.2:ℚ)-k*(x.1:ℚ))=b ↔ (x.2:ℚ)-(k+1/t)*(x.1:ℚ)= -b/t
    constructor
    · intro h
      field_simp [zero]
      linear_combination -h
    · intro h
      field_simp [zero] at h
      linear_combination -h

theorem off_each_level {α : Type*} {A : Finset α} {site : α → ℤ × ℤ}
    (injective : Set.InjOn site (A : Set α)) {p q r : α}
    (hp : p∈A) (hq : q∈A) (hr : r∈A) (pq : p≠q) (pr : p≠r)
    (different : slope (site p-site q)≠slope (site p-site r)) (s : Option ℚ) (b : ℚ) :
    ∃ x∈A, intercept s (site x)≠b := by
  by_contra! all
  have left := eq_slope_of_intercept (fun e => pq (injective hp hq e)) ((all p hp).trans (all q hq).symm)
  have right := eq_slope_of_intercept (fun e => pr (injective hp hr e)) ((all p hp).trans (all r hr).symm)
  exact different (left.symm.trans right)

theorem sampled_level_le_dirs {α : Type*} {A F : Finset α} {site : α → ℤ × ℤ}
    (injective : Set.InjOn site (A : Set α)) (incl : F ⊆ A) (k t b : ℚ)
    (level : ∀ x∈F, height (abscissa k) ordinate t (site x)=b)
    (outside : ∃ p∈A, intercept (originalDirection k t) (site p)≠originalLevel t b) :
    F.card ≤ (dirs A site).card := by
  classical
  obtain ⟨p,hp,hout⟩ := outside
  let s := originalDirection k t
  let v := originalLevel t b
  let f (x : α) := slope (site p-site x)
  have line (x : α) (hx : x∈F) : intercept s (site x)=v := (at_original_level k t b _).mp (level x hx)
  have non (x : α) (hx : x∈F) : p≠x :=
    fun h => hout ((congrArg (fun y => intercept s (site y)) h).trans (line x hx))
  have seen : Set.InjOn f (F : Set α) := by
    intro x hx y hy same
    by_contra ne
    have ds : site x≠site y := fun e => ne (injective (incl hx) (incl hy) e)
    have incx : intercept (f x) (site p)=intercept (f x) (site x) := intercept_slope _ _
    have incy : intercept (f y) (site p)=intercept (f y) (site y) := intercept_slope _ _
    have col : intercept (f x) (site x)=intercept (f x) (site y) :=
      incx.symm.trans (same ▸ incy)
    have slope_eq : f x=s := (eq_slope_of_intercept ds col).trans
      (eq_slope_of_intercept ds ((line x hx).trans (line y hy).symm)).symm
    exact hout ((slope_eq ▸ incx).trans (line x hx))
  have sub : F.image f ⊆ dirs A site := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(p,x),mem_offDiag.mpr ⟨hp,incl hx,non x hx⟩,rfl⟩
  simpa only [card_image_of_injOn seen] using card_le_card sub

end Erdos132.ProjectionSweepCoordinates

#print axioms Erdos132.ProjectionSweepCoordinates.events_card
#print axioms Erdos132.ProjectionSweepCoordinates.at_original_level
#print axioms Erdos132.ProjectionSweepCoordinates.off_each_level
#print axioms Erdos132.ProjectionSweepCoordinates.sampled_level_le_dirs
