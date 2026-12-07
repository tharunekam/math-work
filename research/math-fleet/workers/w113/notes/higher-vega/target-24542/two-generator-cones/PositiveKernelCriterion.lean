import StrictCapacityInterior
open Std Lean.Grind
namespace W113.CapacityQuadratics
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem binary_interior_contact {a b c x y : R} (h : Copos2 a b c)
    (hx : 0 < x) (hy : 0 < y) (zero : q2 a b c x y = 0) : a*x+b*y=0 := by
  obtain ⟨ha,hc,hb⟩ := test2_necessary h
  by_cases sign : 0 ≤ b
  · have ax := OrderedRing.mul_nonneg ha (OrderedRing.sq_nonneg (a:=x))
    have cy := OrderedRing.mul_nonneg hc (OrderedRing.sq_nonneg (a:=y))
    have xy := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg sign (show 0 ≤ x by grind)) (show 0 ≤ y by grind)
    unfold q2 at zero
    have ea : a=0 := by
      by_cases ez : a=0
      · exact ez
      · have positive := OrderedRing.mul_pos (show 0<a by grind) (OrderedRing.sq_pos (a:=x) (by grind))
        grind
    have eb : b=0 := by
      by_cases ez : b=0
      · exact ez
      · have positive := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0<b by grind) hx) hy
        grind
    grind
  · have det : b^2 ≤ a*c := hb.resolve_left sign
    have rest := OrderedRing.mul_nonneg (show 0≤a*c-b^2 by grind) (OrderedRing.sq_nonneg (a:=y))
    have identity := two_squares a b c x y
    by_cases ez : a*x+b*y=0
    · exact ez
    · have square := OrderedRing.sq_pos (a:=a*x+b*y) ez
      grind

theorem first_row_zero_of_contact {a b c d e f x y z : R} (h : Copos3 a b c d e f)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (zero : q3 a b c d e f x y z=0) :
    a*x+b*y+c*z=0 := by
  let l := b*y+c*z
  let t := d*y^2+2*e*y*z+f*z^2
  have binary : Copos2 a l t := by
    intro u v hu hv
    have q := h u (v*y) (v*z) hu
      (OrderedRing.mul_nonneg hv (show 0≤y by grind)) (OrderedRing.mul_nonneg hv (show 0≤z by grind))
    unfold q3 at q
    unfold q2
    dsimp [l,t]
    grind
  have eq : q2 a l t x 1 = 0 := by
    unfold q2
    dsimp [l,t]
    unfold q3 at zero
    grind
  have r := binary_interior_contact binary hx (show (0:R)<1 by grind) eq
  dsimp [l] at r
  grind

theorem all_rows_zero_of_contact {a b c d e f x y z : R} (h : Copos3 a b c d e f)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (zero : q3 a b c d e f x y z=0) :
    a*x+b*y+c*z=0 ∧ b*x+d*y+e*z=0 ∧ c*x+e*y+f*z=0 := by
  have second : Copos3 d b e a c f := by
    intro u v w hu hv hw
    have old := h v u w hv hu hw
    unfold q3 at old ⊢
    grind
  have third : Copos3 f c e a b d := by
    intro u v w hu hv hw
    have old := h v w u hv hw hu
    unfold q3 at old ⊢
    grind
  have eq2 : q3 d b e a c f y x z=0 := by unfold q3 at zero ⊢; grind
  have eq3 : q3 f c e a b d z x y=0 := by unfold q3 at zero ⊢; grind
  exact ⟨first_row_zero_of_contact h hx hy hz zero,
    by have := first_row_zero_of_contact second hy hx hz eq2; grind,
    by have := first_row_zero_of_contact third hz hx hy eq3; grind⟩

/-- A copositive three-variable form is strictly positive inside if and only if its kernel
contains no vector with three strictly positive coordinates. -/
theorem positive_kernel_criterion {a b c d e f : R} (weak : Copos3 a b c d e f) :
    (∀ x y z : R, 0<x → 0<y → 0<z → 0<q3 a b c d e f x y z) ↔
    (∀ x y z : R, 0<x → 0<y → 0<z →
      ¬(a*x+b*y+c*z=0 ∧ b*x+d*y+e*z=0 ∧ c*x+e*y+f*z=0)) := by
  constructor
  · intro strict x y z hx hy hz rows
    obtain ⟨ra,rb,rc⟩ := rows
    have ident : q3 a b c d e f x y z =
      x*(a*x+b*y+c*z)+y*(b*x+d*y+e*z)+z*(c*x+e*y+f*z) := by unfold q3; grind
    have pos := strict x y z hx hy hz
    rw [ident,ra,rb,rc] at pos
    grind
  · intro nok x y z hx hy hz
    have nonneg := weak x y z (by grind) (by grind) (by grind)
    by_cases hp : 0<q3 a b c d e f x y z
    · exact hp
    · have rows := all_rows_zero_of_contact weak hx hy hz (show q3 a b c d e f x y z=0 by grind)
      exact False.elim (nok x y z hx hy hz rows)
#print axioms positive_kernel_criterion
end W113.CapacityQuadratics
