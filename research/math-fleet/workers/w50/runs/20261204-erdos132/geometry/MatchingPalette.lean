import DyadicRare

namespace Erdos132.MatchingPalette

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A fixed-point-free involution partitions a linearly ordered label set
into pairs, with the order furnishing a consistent Boolean side. -/
theorem orbit_code {κ : Type*} [LinearOrder κ] (f : κ→κ)
    (twice : Function.Involutive f) (moves : ∀ c, f c≠c) (x y : κ) :
    y=f x ↔ min x (f x)=min y (f y) ∧ decide (x<f x) ≠ decide (y<f y) := by
  constructor
  · rintro rfl
    rw [twice x,min_comm (f x) x]
    by_cases h : x<f x
    · simp [h,not_lt_of_ge h.le]
    · have hh : f x<x := lt_of_le_of_ne (le_of_not_gt h) (moves x)
      simp [h,hh]
  · rintro ⟨g,b⟩
    by_cases h : x<f x
    · by_cases k : y<f y
      · simp [h,k] at b
      · rw [min_eq_left h.le,min_eq_right (le_of_not_gt k)] at g
        have eq := congrArg f g
        simpa only [twice y] using eq.symm
    · by_cases k : y<f y
      · rw [min_eq_right (le_of_not_gt h),min_eq_left k.le] at g
        exact g.symm
      · simp [h,k] at b

/-- If belonging to a palette of physical lengths is recognized by swapping
two site labels in an involution, its largest realized length is globally rare. -/
theorem max_rare {κ : Type*} [LinearOrder κ] (A : Finset Plane)
    (tag : Plane→κ) (f : κ→κ) (twice : Function.Involutive f) (moves : ∀ c, f c≠c)
    (good : ℝ→Prop)
    (detect : ∀ p∈A, ∀ q∈A, p≠q → (good (dist p q) ↔ tag q=f (tag p)))
    (realized : ∃ p∈A, ∃ q∈A, p≠q ∧ good (dist p q)) :
    ∃ d∈rareDistances A, good d := by
  classical
  let D := A.offDiag.image fun e => dist e.1 e.2
  let J := D.filter good
  obtain ⟨p,hp,q,hq,ne,yes⟩ := realized
  have member (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A)
      (different : x≠y) (value : good (dist x y)) : dist x y∈J :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,different⟩,rfl⟩,value⟩
  have nonempty : J.Nonempty := ⟨dist p q,member p hp q hq ne yes⟩
  let d := J.max' nonempty
  obtain ⟨hD,hd⟩ := mem_filter.mp (max'_mem J nonempty)
  have pos : 0<d := by
    obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp hD
    change dist x y=d at e
    exact e ▸ dist_pos.mpr (mem_offDiag.mp hxy).2.2
  let group (x : Plane) := min (tag x) (f (tag x))
  let side (x : Plane) := decide (tag x<f (tag x))
  have enc (x y : Plane) : tag y=f (tag x) ↔ group x=group y ∧ side x≠side y :=
    orbit_code f twice moves (tag x) (tag y)
  have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A)
      (g : group x=group y) (b : side x≠side y) : dist x y≤d := by
    have n : x≠y := fun h => b (congrArg side h)
    exact le_max' J _ (member x hx y hy n ((detect x hx y hy n).mpr ((enc x y).mpr ⟨g,b⟩)))
  have internal (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A)
      (h : dist x y=d) : group x=group y ∧ side x≠side y := by
    have n := dist_pos.mp (show 0<dist x y by rwa [h])
    exact (enc x y).mp ((detect x hx y hy n).mp (by rwa [h]))
  have bound := DyadicRare.block_bound A group side d pos upper internal
  exact ⟨d,mem_filter.mpr ⟨hD,CollinearRare.realized_pos hD,bound⟩,hd⟩

#print axioms orbit_code
#print axioms max_rare
end Erdos132.MatchingPalette
