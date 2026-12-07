import IntegralProjectionSound
import SpectrumGeometry

namespace Erdos132.IntegralProjection

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedSpectrum (System Equation key_value)
open Erdos132.ReflectedSparse (eval)
open Erdos132.ReflectedPattern (assign colour)
open Erdos132.IntegralAnchor (value root_irrational)

/-- A checked mixed-Gram word and its checked coefficient model force the
entire physical squared spectrum into one explicitly represented real field. -/
theorem physical_parameters {n : ℕ} [NeZero n] (s : System) [NeZero s.palette]
    (m : Model) (w : List (Nat × Int)) (hk : s.palette≤8)
    (size : m.lengths.length=s.palette) (systems : s.checkedAt n=true)
    (models : m.checked (s.equations.map Equation.target) w=true)
    (discriminant : ¬IsSquare (m.trace^2+4*m.constantTerm))
    (p : Fin n → Plane) (x : Fin s.palette → ℝ)
    (inj : Function.Injective x) (nz : ∀i,x i≠0)
    (edge : ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=s.palette) s.word i j)) :
    ∃ β : ℝ, Irrational β ∧ β^2=(m.trace:ℝ)*β+m.constantTerm ∧
      ∀ i : Fin s.palette,(m.D:ℝ)*x i=x 0*value β (m.lengths.getD i.val default) := by
  have forced := System.realizationAt hk systems p x inj nz edge
  have old (q) (hq : q∈s.equations.map Equation.target) : eval (assign x) q=0 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact forced r hr
  have atLabel (i : Fin s.palette) : eval (assign x) (coord i.val)=x i := key_value hk x i
  have base : eval (assign x) (coord 0)=x 0 := by simpa using atLabel 0
  obtain ⟨β,shape,coords⟩ := Model.parameters models (assign x) old (base.symm ▸ nz 0)
  refine ⟨β,root_irrational shape discriminant,shape,?_⟩
  intro i
  have eq := coords i.val (size.symm ▸ i.isLt)
  rw [atLabel i,base] at eq
  exact eq

end Erdos132.IntegralProjection
#print axioms Erdos132.IntegralProjection.physical_parameters
