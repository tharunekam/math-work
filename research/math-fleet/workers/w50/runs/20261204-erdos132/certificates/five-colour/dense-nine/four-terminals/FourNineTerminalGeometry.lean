import FourNineTerminals
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Erdos132.FourNineTerminalGeometry
open Erdos132.FourNineTerminals EuclideanGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def slot (a b : ℕ) : ℕ := a*(17-a)/2+(b-a-1)

def Realizes (w : ℕ) : Prop :=
  ∃ (f : Fin 9 → Plane) (radius : ℕ → ℝ), Function.Injective f ∧
    ∀ i j : Fin 9, i<j → dist (f i) (f j)=radius (colour w (slot i.val j.val))

/-- The three sites 5, 7 and 8 lie on two circles with distinct centres
whenever these six exact labelled edges have their prescribed colours. -/
theorem impossible (w : ℕ) (screen : ThreeIntersections w) : ¬Realizes w := by
  rintro ⟨f,radius,inj,lengths⟩
  let C : Sphere Plane := ⟨f 0,radius 2⟩
  let D : Sphere Plane := ⟨f 1,radius 1⟩
  have different : C≠D := by
    intro eq
    exact inj.ne (by decide : (0:Fin 9)≠1) (congrArg Sphere.center eq)
  have e05 : f 5 ∈ C := by
    apply mem_sphere'.mpr
    have e := lengths (0:Fin 9) (5:Fin 9) (by decide)
    change dist (f 0) (f 5)=radius (colour w 4) at e
    exact e.trans (congrArg radius screen.e05)
  have e07 : f 7 ∈ C := by
    apply mem_sphere'.mpr
    have e := lengths (0:Fin 9) (7:Fin 9) (by decide)
    change dist (f 0) (f 7)=radius (colour w 6) at e
    exact e.trans (congrArg radius screen.e07)
  have e08 : f 8 ∈ C := by
    apply mem_sphere'.mpr
    have e := lengths (0:Fin 9) (8:Fin 9) (by decide)
    change dist (f 0) (f 8)=radius (colour w 7) at e
    exact e.trans (congrArg radius screen.e08)
  have e15 : f 5 ∈ D := by
    apply mem_sphere'.mpr
    have e := lengths (1:Fin 9) (5:Fin 9) (by decide)
    change dist (f 1) (f 5)=radius (colour w 11) at e
    exact e.trans (congrArg radius screen.e15)
  have e17 : f 7 ∈ D := by
    apply mem_sphere'.mpr
    have e := lengths (1:Fin 9) (7:Fin 9) (by decide)
    change dist (f 1) (f 7)=radius (colour w 13) at e
    exact e.trans (congrArg radius screen.e17)
  have e18 : f 8 ∈ D := by
    apply mem_sphere'.mpr
    have e := lengths (1:Fin 9) (8:Fin 9) (by decide)
    change dist (f 1) (f 8)=radius (colour w 14) at e
    exact e.trans (congrArg radius screen.e18)
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (by simp [Plane] : Module.finrank ℝ Plane=2) different
    (inj.ne (by decide : (5:Fin 9)≠7)) e05 e07 e08 e15 e17 e18 with eq | eq
  · exact inj.ne (by decide : (8:Fin 9)≠5) eq
  · exact inj.ne (by decide : (8:Fin 9)≠7) eq

theorem term0_impossible : ¬Realizes word0 := impossible _ term0
theorem term1_impossible : ¬Realizes word1 := impossible _ term1
theorem term2_impossible : ¬Realizes word2 := impossible _ term2
theorem term3_impossible : ¬Realizes word3 := impossible _ term3
end Erdos132.FourNineTerminalGeometry
#print axioms Erdos132.FourNineTerminalGeometry.impossible
#print axioms Erdos132.FourNineTerminalGeometry.term0_impossible
#print axioms Erdos132.FourNineTerminalGeometry.term1_impossible
#print axioms Erdos132.FourNineTerminalGeometry.term2_impossible
#print axioms Erdos132.FourNineTerminalGeometry.term3_impossible
