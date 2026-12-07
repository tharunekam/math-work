import FourPointScaleAlgebra
import PlanarGram
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace Erdos132.FourPointSeparated
open Finset
open Erdos132.PlanarGram (Plane)
open scoped Classical

noncomputable def lengths (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun e => dist e.1 e.2)

def Separated (A : Finset Plane) : Prop :=
  ∀ s ∈ lengths A, ∀ t ∈ lengths A, s<t → 2*s≤t

def UltrametricOn (A : Finset Plane) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, dist x z≤max (dist x y) (dist y z)

theorem length_mem {A : Finset Plane} {x y : Plane} (hx : x ∈ A) (hy : y ∈ A)
    (ne : x≠y) : dist x y ∈ lengths A :=
  mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩

private theorem measured (a b : Plane) :
    FourPointScaleAlgebra.difference (a 0) (a 1) (b 0) (b 1)=(dist a b)^2 :=
  (PlanarGram.sqDist_coords a b).symm

private theorem median (x m y w : Plane) (same : dist m y=dist x m)
    (doubled : dist x y=2*dist x m) :
    (dist w x)^2+(dist w y)^2=2*((dist w m)^2+(dist x m)^2) := by
  have defect := FourPointScaleAlgebra.midpoint_defect (x 0) (x 1) (m 0) (m 1) (y 0) (y 1)
  rw [measured x m,measured m y,measured x y,same,doubled] at defect
  have zero : (x 0+y 0-2*m 0)^2+(x 1+y 1-2*m 1)^2=0 := by nlinarith only [defect]
  have first : x 0+y 0=2*m 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith only [zero,sq_nonneg (x 1+y 1-2*m 1),sq_nonneg (x 0+y 0-2*m 0)]))
  have second : x 1+y 1=2*m 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith only [zero,sq_nonneg (x 1+y 1-2*m 1),sq_nonneg (x 0+y 0-2*m 0)]))
  have out := FourPointScaleAlgebra.midpoint_energy (x 0) (x 1) (m 0) (m 1)
    (y 0) (y 1) (w 0) (w 1) first second
  simpa only [measured] using out

private theorem no_fourth {u v c d : ℝ} (pv : 0<v) (pc : 0<c) (pd : 0<d)
    (big : v≤u) (triangle : u≤c+d) (energy : u^2+v^2=2*(c^2+d^2))
    (gc : c<u → 2*c≤u) (gd : d<u → 2*d≤u) : False := by
  have vv := pow_le_pow_left₀ pv.le big 2
  have cu : c<u := by
    by_contra! under
    have bounds := pow_le_pow_left₀ (pv.le.trans big) under 2
    linarith only [vv,bounds,energy,sq_pos_of_pos pd]
  have du : d<u := by
    by_contra! under
    have bounds := pow_le_pow_left₀ (pv.le.trans big) under 2
    linarith only [vv,bounds,energy,sq_pos_of_pos pc]
  have a := gc cu
  have b := gd du
  have same : c=d := by linarith
  have out : u=2*d := by linarith
  rw [same,out] at energy
  nlinarith only [energy,sq_pos_of_pos pv]

/-- A nonultrametric triangle in a two-separated spectrum would have
lengths d,d,2d. Its median identity excludes every fourth site. -/
theorem ultra_of_separated (A : Finset Plane) (size : 3<A.card)
    (sep : Separated A) : UltrametricOn A := by
  classical
  intro x hx m hm y hy
  by_contra failed
  have large : max (dist x m) (dist m y)<dist x y := lt_of_not_ge failed
  have lo₁ := (le_max_left (dist x m) (dist m y)).trans_lt large
  have lo₂ := (le_max_right (dist x m) (dist m y)).trans_lt large
  have xm : x≠m := by intro h; subst m; exact (lt_irrefl _) lo₂
  have my : m≠y := by intro h; subst m; exact (lt_irrefl _) lo₁
  have xy : x≠y := dist_pos.mp ((dist_nonneg : 0≤dist x m).trans_lt lo₁)
  have sx := length_mem hx hm xm
  have sy := length_mem hm hy my
  have sxy := length_mem hx hy xy
  have g₁ := sep _ sx _ sxy lo₁
  have g₂ := sep _ sy _ sxy lo₂
  have triangle := dist_triangle x m y
  have same : dist m y=dist x m := by linarith
  have doubled : dist x y=2*dist x m := by linarith
  have small : ({x,m,y} : Finset Plane).card<A.card := (card_le_three).trans_lt size
  obtain ⟨w,hw,out⟩ := exists_mem_notMem_of_card_lt_card small
  have wx : w≠x := fun h => out (by simp [h])
  have wm : w≠m := fun h => out (by simp [h])
  have wy : w≠y := fun h => out (by simp [h])
  have a := length_mem hw hx wx
  have b := length_mem hw hy wy
  have c := length_mem hw hm wm
  have energy := median x m y w same doubled
  rcases le_total (dist w x) (dist w y) with last | first
  · have tri : dist w y≤dist w m+dist x m := by simpa only [same] using dist_triangle w m y
    exact no_fourth (dist_pos.mpr wx) (dist_pos.mpr wm) (dist_pos.mpr xm) last tri
      ((add_comm _ _).trans energy) (sep _ c _ b) (sep _ sx _ b)
  · have tri : dist w x≤dist w m+dist x m := by simpa only [dist_comm m x] using dist_triangle w m x
    exact no_fourth (dist_pos.mpr wy) (dist_pos.mpr wm) (dist_pos.mpr xm) first tri
      energy (sep _ c _ a) (sep _ sx _ a)

end Erdos132.FourPointSeparated

#print axioms Erdos132.FourPointSeparated.ultra_of_separated
