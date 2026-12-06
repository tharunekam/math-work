import LatticeDirections
import DirectionCardinality
import Mathlib.Tactic

namespace Erdos132.LatticeDirections

open Finset
open scoped Classical

/-- Equality of intercepts means that the two sites belong to the same
line of the given slope. A vertical line is labelled by its x-coordinate. -/
def intercept (s : Option ℚ) (x : ℤ × ℤ) : ℚ :=
  match s with
  | none => (x.1:ℚ)
  | some k => (x.2:ℚ)-k*(x.1:ℚ)

private theorem slope_sub (a b c d : ℤ) :
    slope ((a,b)-(c,d)) = if a=c then none else some (((b:ℚ)-(d:ℚ))/((a:ℚ)-(c:ℚ))) := by
  change (if a-c=0 then none else some (((b-d:ℤ):ℚ)/((a-c:ℤ):ℚ)))=_
  simp only [sub_eq_zero,Int.cast_sub]

theorem intercept_slope (x y : ℤ × ℤ) :
    intercept (slope (x-y)) x=intercept (slope (x-y)) y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  rw [slope_sub]
  by_cases eq : a=c
  · subst c
    simp [intercept]
  · have denom : (a:ℚ)-(c:ℚ)≠0 := by exact_mod_cast (sub_ne_zero.mpr eq)
    simp only [if_neg eq,intercept]
    field_simp [denom]
    ring

theorem eq_slope_of_intercept {x y : ℤ × ℤ} (ne : x≠y) {k : Option ℚ}
    (same : intercept k x=intercept k y) : k=slope (x-y) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  rw [slope_sub]
  cases k with
  | none =>
    have ac : a=c := by exact_mod_cast (show (a:ℚ)=(c:ℚ) from same)
    simp [ac]
  | some k =>
    change (b:ℚ)-k*(a:ℚ)=(d:ℚ)-k*(c:ℚ) at same
    by_cases ac : a=c
    · subst c
      have bd : b=d := by exact_mod_cast (sub_right_cancel same)
      exact (ne (Prod.ext rfl bd)).elim
    · rw [if_neg ac]
      apply congrArg some
      have denom : (a:ℚ)-(c:ℚ)≠0 := by exact_mod_cast (sub_ne_zero.mpr ac)
      apply (eq_div_iff denom).mpr
      linear_combination -same

private noncomputable def between {α : Type} {A : Finset α} {site : α → ℤ × ℤ}
    (base : ↥(dirs A site)) (x y : ↥A) : ↥(dirs A site) :=
  if ne : x.val≠y.val then
    ⟨slope (site x.val-site y.val),mem_image.mpr ⟨(x.val,y.val),mem_offDiag.mpr
      ⟨x.property,y.property,ne⟩,rfl⟩⟩
  else base

private noncomputable def model {α : Type} {A : Finset α} {site : α → ℤ × ℤ}
    (injective : Set.InjOn site (A : Set α)) (base : ↥(dirs A site)) :
    DirectionIncidence.Directions ↥A ↥(dirs A site) where
  line d x y := intercept d.val (site x.val)=intercept d.val (site y.val)
  direction := between base
  refl _ _ := rfl
  symm := Eq.symm
  trans := Eq.trans
  unique := by
    intro k l x y ne hx hy
    have different : site x.val≠site y.val := fun eq =>
      ne (Subtype.ext (injective x.property y.property eq))
    exact Subtype.ext ((eq_slope_of_intercept different hx).trans (eq_slope_of_intercept different hy).symm)
  incident := by
    intro x y
    change intercept (between base x y).val (site x.val)=intercept (between base x y).val (site y.val)
    by_cases ne : x.val≠y.val
    · simpa only [between,dif_pos ne] using intercept_slope (site x.val) (site y.val)
    · have same : x.val=y.val := not_ne_iff.mp ne
      rw [same]

/-- Distinct directions from p to the two other pins supply a noncollinear
triple. The signed-direction bound is the finite incidence theorem applied
to actual rational slopes of the given site map. -/
theorem card_le_directions {α : Type} (A : Finset α) (site : α → ℤ × ℤ)
    (injective : Set.InjOn site (A : Set α)) {p q r : α} (hp : p∈A) (hq : q∈A) (hr : r∈A)
    (pq : p≠q) (pr : p≠r) (different : slope (site p-site q)≠slope (site p-site r)) :
    A.card≤((dirs A site).card-1)^2 := by
  classical
  let P : ↥A := ⟨p,hp⟩
  let Q : ↥A := ⟨q,hq⟩
  let R : ↥A := ⟨r,hr⟩
  let base : ↥(dirs A site) := ⟨slope (site p-site q),
    mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,pq⟩,rfl⟩⟩
  let I := model injective base
  have pq' : P ≠ Q := fun eq => pq (congrArg Subtype.val eq)
  have pr' : site p≠site r := fun eq => pr (injective hp hr eq)
  have dir : (I.direction P Q).val=slope (site p-site q) := by
    change (between base P Q).val=_
    simp only [P,Q,between,dif_pos pq]
  have outside : ¬ I.line (I.direction P Q) P R := by
    change ¬ intercept (I.direction P Q).val (site p)=intercept (I.direction P Q).val (site r)
    rw [dir]
    exact fun h => different (eq_slope_of_intercept pr' h)
  simpa only [Fintype.card_coe] using I.card_le_directions P Q R pq' outside

end Erdos132.LatticeDirections

#print axioms Erdos132.LatticeDirections.intercept_slope
#print axioms Erdos132.LatticeDirections.eq_slope_of_intercept
#print axioms Erdos132.LatticeDirections.card_le_directions
