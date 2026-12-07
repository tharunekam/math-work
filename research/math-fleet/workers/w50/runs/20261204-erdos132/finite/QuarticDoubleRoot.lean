import QuarticEliminant
import QuadraticPaletteField

namespace Erdos132.QuarticDoubleRoot
open Erdos132.QuadraticPaletteField Erdos132.QuarticEliminant

/-- A double root of a genuine quartic over a real subfield cannot have
independent constant, first and second powers over that subfield. The
proof gives explicit quadratic coefficients and handles their simultaneous
vanishing by recovering a nontrivial linear equation. -/
theorem dependent (K : Subfield ℝ) (a b c d e : K) (x : ℝ) (ha : (a:ℝ)≠0)
    (root : value (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) (e:ℝ) x=0)
    (tangent : slope (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) x=0) : ¬Independent K x := by
  intro free
  let A : K := 8*a*c-3*b^2
  let B : K := 12*a*d-2*b*c
  let C : K := 16*a*e-b*d
  have vanishes : (A:ℝ)*x^2+(B:ℝ)*x+(C:ℝ)=0 := by
    dsimp only [A,B,C]
    push_cast
    rw [eliminate,root,tangent]
    ring
  obtain ⟨az,bz,_⟩ := free A B C vanishes
  have za : 8*(a:ℝ)*(c:ℝ)-3*(b:ℝ)^2=0 := by simpa [A] using az
  have zb : 12*(a:ℝ)*(d:ℝ)-2*(b:ℝ)*(c:ℝ)=0 := by simpa [B] using bz
  have cube := triple (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) x
  rw [tangent,za,zb] at cube
  have lin : 4*(a:ℝ)*x+(b:ℝ)=0 := by
    by_contra ne
    have nonzero := pow_ne_zero 3 ne
    apply nonzero
    linarith only [cube]
  have eq : ((4*a:K):ℝ)*x+(b:ℝ)=0 := by simpa using lin
  have z := (linear free (4*a) b eq).1
  have prod : 4*(a:ℝ)=0 := by simpa using z
  exact ha (by linarith only [prod])

end Erdos132.QuarticDoubleRoot
#print axioms Erdos132.QuarticDoubleRoot.dependent
