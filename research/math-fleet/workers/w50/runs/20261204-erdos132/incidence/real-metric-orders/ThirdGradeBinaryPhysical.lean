import ThirdGradeTriangleLines
import Mathlib

namespace Erdos132.ThirdGradeTriangle

open Erdos132.PlanarGram
open Erdos132.BinaryTriangleLines
open Finset

/-- Four distinct exterior observers seeing the same pair of squared levels on three pins
force the pins to be equilateral and the squared levels to be 1/3 and either 4/3 or 7/3. -/
theorem four_binary_observers {s : Fin 3} {a b c : Plane} {l h : ℝ}
    (pos : 0<h) (e₀ : sqDist a b=(sideR s:ℝ)) (e₁ : sqDist a c=(sideR s:ℝ))
    (e₂ : sqDist b c=(sideT s:ℝ)) (S : Finset Plane) (many : 4 ≤ S.card)
    (sees : ∀ x ∈ S, (sqDist a x=l ∨ sqDist a x=l+h) ∧
      (sqDist b x=l ∨ sqDist b x=l+h) ∧ (sqDist c x=l ∨ sqDist c x=l+h)) :
    s=0 ∧ l=1/3 ∧ (l+h=4/3 ∨ l+h=7/3) := by
  classical
  have good : oriented a b c≠0 := by
    intro bad
    have impossible := den_of_points a b c
    rw [e₀,e₁,e₂,bad] at impossible
    apply nondegenerate s
    simpa using impossible
  have get (x : S) : ∃ i : Fin 8, profile a b c x.val l h i := by
    obtain ⟨u,v,w⟩ := sees x.val x.property
    exact profile_exists a b c x.val l h u v w
  choose code hc using get
  have inj : Function.Injective code := by
    intro x y hxy
    apply Subtype.ext
    have P := hc x
    rw [hxy] at P
    have Q := hc y
    exact fixed_pins good (P.1.trans Q.1.symm) (P.2.1.trans Q.2.1.symm) (P.2.2.trans Q.2.2.symm)
  let C := Finset.univ.image code
  have count : 4 ≤ C.card := by
    simpa [C,Finset.card_image_of_injective _ inj] using many
  let f (i : Fin 4) := C.orderEmbOfFin rfl (Fin.castLE count i)
  have increasing : StrictMono f := by
    intro i j hij
    apply (C.orderEmbOfFin rfl).strictMono
    exact hij
  let Y := (den (sideR s) (sideR s) (sideT s)*l-(sideR s:ℝ)*(sideR s:ℝ)*(sideT s:ℝ))/h
  have row (i : Fin 4) : Y=((line s (f i)).1:ℝ) + h*((line s (f i)).2:ℝ) := by
    have mem : f i ∈ C := C.orderEmbOfFin_mem rfl _
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp mem
    apply (div_eq_iff (ne_of_gt pos)).mpr
    rw [← hx]
    exact (normalized_line e₀ e₁ e₂ (hc x)).trans (mul_comm _ _)
  have eqs : ∀ u : Fin 4, Y=((four s (f 0) (f 1) (f 2) (f 3) u).1:ℝ) +
      h*((four s (f 0) (f 1) (f 2) (f 3) u).2:ℝ) := by
    intro u
    fin_cases u
    · exact row 0
    · exact row 1
    · exact row 2
    · exact row 3
  obtain ⟨shape,steps,z⟩ := intersection (increasing (by decide : (0:Fin 4)<1))
    (increasing (by decide : (1:Fin 4)<2)) (increasing (by decide : (2:Fin 4)<3)) pos eqs
  subst s
  have z' : (3*l-1)/h=0 := by
    norm_num [Y,sideR,sideT,den] at z
    exact z
  have low := (div_eq_zero_iff.mp z').resolve_right (ne_of_gt pos)
  refine ⟨rfl,by linarith,?_⟩
  rcases steps with step|step
  · left; linarith
  · right; linarith

#print axioms four_binary_observers

end Erdos132.ThirdGradeTriangle
