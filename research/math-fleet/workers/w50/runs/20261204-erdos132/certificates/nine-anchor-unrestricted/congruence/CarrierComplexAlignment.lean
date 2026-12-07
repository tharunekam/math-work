import EuclideanCarrier
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos132.EuclideanCarrier.ComplexModel

open ComplexConjugate

/-- Lattice coordinates in the Euclidean unit basis meeting at sixty degrees. -/
noncomputable def coord (p : Point) : ℂ :=
  ⟨(p.1:ℝ)+(p.2:ℝ)/2,(Real.sqrt 3/2)*(p.2:ℝ)⟩

theorem coord_injective : Function.Injective coord := by
  intro p q eq
  have im := congrArg Complex.im eq
  change (Real.sqrt 3/2)*(p.2:ℝ)=(Real.sqrt 3/2)*(q.2:ℝ) at im
  have y := mul_left_cancel₀ (by positivity : (Real.sqrt 3/2:ℝ)≠0) im
  have re := congrArg Complex.re eq
  change (p.1:ℝ)+(p.2:ℝ)/2=(q.1:ℝ)+(q.2:ℝ)/2 at re
  rw [y] at re
  have x := add_right_cancel re
  exact Prod.ext (by exact_mod_cast x) (by exact_mod_cast y)

theorem coord_plus (p q : Point) : coord (plus p q)=coord p+coord q := by
  apply Complex.ext <;> simp [coord,plus] <;> ring

theorem coord_minus (p q : Point) : coord (minus p q)=coord p-coord q := by
  apply Complex.ext <;> simp [coord,minus] <;> ring

theorem coord_scale (k : Int) (p : Point) : coord (scaled k p)=(k:ℂ)*coord p := by
  apply Complex.ext <;> simp [coord,scaled,Complex.mul_re,Complex.mul_im] <;> ring

theorem coord_conjugate (p : Point) : coord (conjugate p)=conj (coord p) := by
  apply Complex.ext <;> simp [coord,conjugate] <;> ring

theorem coord_multiply (p q : Point) : coord (multiply p q)=coord p*coord q := by
  apply Complex.ext
  · simp [coord,multiply,Complex.mul_re]
    linear_combination ((p.2:ℝ)*(q.2:ℝ)/4)*(Real.sq_sqrt (by norm_num : (0:ℝ)≤3))
  · simp [coord,multiply,Complex.mul_im]
    ring

theorem norm_conjugate (p : Point) : coord p*conj (coord p)=(normSq p : ℂ) := by
  have algebra : multiply p (conjugate p)=(normSq p,0) := by
    apply Prod.ext <;> simp [multiply,conjugate,normSq] <;> ring
  rw [←coord_conjugate,←coord_multiply,algebra]
  apply Complex.ext <;> simp [coord]

noncomputable def twist (mirror : Bool) (z : ℂ) : ℂ := if mirror then conj z else z

def adjust (mirror : Bool) (p : Point) := if mirror then conjugate p else p

theorem coord_adjust (mirror : Bool) (p : Point) : coord (adjust mirror p)=twist mirror (coord p) := by
  cases mirror <;> simp [adjust,twist,coord_conjugate]

theorem norm_adjust (mirror : Bool) (p q : Point) :
    normSq (minus (adjust mirror q) (adjust mirror p))=normSq (minus q p) := by
  cases mirror <;> simp [adjust,conjugate,normSq,minus] <;> ring

/-- On every lattice point the exact integer motion equals the given continuous
similarity after clearing the denominator. The continuous multiplier has either
orientation and may have arbitrary nonzero scale. -/
theorem alignment_exact (mirror : Bool) (p q x y z : Point) (a c : ℂ)
    (hitX : coord x=a+c*twist mirror (coord p))
    (hitY : coord y=a+c*twist mirror (coord q))
    (clears : (denominator/normSq (minus q p))*normSq (minus q p)=denominator) :
    coord ((alignment mirror p q x y).act z)=(denominator:ℂ)*(a+c*twist mirror (coord z)) := by
  let u := adjust mirror p
  let v := adjust mirror q
  let δ := minus v u
  let d := normSq δ
  let k := denominator/d
  let H := scaled k (multiply (minus y x) (conjugate δ))
  let t := minus (scaled denominator x) (multiply H u)
  have original : d=normSq (minus q p) := norm_adjust mirror p q
  have total : k*d=denominator := by simpa only [k,original] using clears
  have delta : coord (minus y x)=c*coord δ := by
    change coord (minus y x)=c*coord (minus v u)
    rw [coord_minus,coord_minus,hitY,hitX]
    change _=c*(coord (adjust mirror q)-coord (adjust mirror p))
    rw [coord_adjust,coord_adjust]
    ring
  have factor : coord H=(denominator:ℂ)*c := by
    change coord (scaled k (multiply (minus y x) (conjugate δ)))=_
    rw [coord_scale,coord_multiply,coord_conjugate,delta]
    calc (k:ℂ)*(c*coord δ*conj (coord δ))=c*((k:ℂ)*(coord δ*conj (coord δ))) := by ring
      _ = (denominator:ℂ)*c := by rw [norm_conjugate,←Int.cast_mul,total]; ring
  have shift : coord t=(denominator:ℂ)*coord x-coord H*coord u := by
    exact (coord_minus _ _).trans (by rw [coord_scale,coord_multiply])
  change coord (plus (multiply H (adjust mirror z)) t)=_
  rw [coord_plus,coord_multiply,shift,factor,hitX]
  simp only [u,coord_adjust]
  ring

end Erdos132.EuclideanCarrier.ComplexModel
#print axioms Erdos132.EuclideanCarrier.ComplexModel.coord_injective
#print axioms Erdos132.EuclideanCarrier.ComplexModel.coord_multiply
#print axioms Erdos132.EuclideanCarrier.ComplexModel.alignment_exact
