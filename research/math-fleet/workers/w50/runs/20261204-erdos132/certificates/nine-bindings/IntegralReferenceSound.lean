import IntegralReference
import IntegralPhysicalSpectrum
import NonSquareInputs

namespace Erdos132.IntegralReference

open Erdos132.IntegralAnchor (Datum value)
open Erdos132.IntegralProjection (Model)
open Erdos132.ReflectedSpectrum (System Equation)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.ReflectedPattern (colour)
open Erdos132.PlanarGram (Plane sqDist)

/-- A checked finite row supplies both its Euclidean projective model and the
irrationality needed to compare every pair of stored algebraic lengths. -/
theorem realized (s : System) [NeZero s.palette] (m : Model) (old : List Poly)
    (d : Datum) (c : Pins) (w : List (Nat × Int))
    (same : consistent s m old d c = true) (hk : s.palette≤8)
    (sys : s.checkedAt 9 = true) (forms : m.checked old w=true)
    (p : Fin 9 → Plane) (x : Fin s.palette → ℝ)
    (inj : Function.Injective x) (nz : ∀i,x i≠0)
    (edge : ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=s.palette) s.word i j)) :
    ∃ β : ℝ, Irrational β ∧ β^2=(d.trace:ℝ)*β+d.constant ∧
      ∀ i : Fin s.palette,(m.D:ℝ)*x i=x 0*value β (d.lengths.getD i.val default) := by
  have allData : c.correct d=true ∧ s.palette=d.lengths.length ∧ s.word=d.word ∧
      m.lengths=d.lengths ∧ m.trace=d.trace ∧ m.constantTerm=d.constant ∧
      old=s.equations.map Equation.target ∧ d.trace^2+4*d.constant∈discriminants := by
    simpa [consistent,and_assoc] using same
  obtain ⟨_,size,_,lens,T,C,inputs,disc⟩ := allData
  have nonsq : ¬IsSquare (m.trace^2+4*m.constantTerm) := by
    rw [T,C]
    apply of_decide_eq_true
    exact List.all_eq_true.mp Erdos132.IntegralProjection.catalogue_discriminants
      (d.trace^2+4*d.constant) disc
  have parameters := Erdos132.IntegralProjection.physical_parameters s m w hk
    (lens.symm ▸ size.symm) sys (inputs ▸ forms) nonsq p x inj nz edge
  simpa only [lens,T,C] using parameters

end Erdos132.IntegralReference
#print axioms Erdos132.IntegralReference.realized
