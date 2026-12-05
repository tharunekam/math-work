import GramOddResidues

namespace Erdos132.PrimitiveGramGaps

open Erdos132.IndependentDistanceClique (gram)

/-- Six integer labels in one class modulo g have doubled Gram determinant
congruent to 4 t³ modulo g, even for composite g. -/
theorem congruence (t g a b c d e f : ℤ) :
    g ∣ gram (t+g*a) (t+g*b) (t+g*c) (t+g*d) (t+g*e) (t+g*f) - 4*t^3 := by
  let s := a+b+c+d+e+f
  let cubic := gram a b c d e f
  let quadratic := gram (1+a) (1+b) (1+c) (1+d) (1+e) (1+f) - cubic - 4 - 2*s
  refine ⟨2*t^2*s+g*t*quadratic+g^2*cubic,?_⟩
  dsimp [quadratic,cubic,s,gram]
  ring

/-- A vanishing Gram relation with six labels in one primitive residue
class forces the common modulus to divide two. The example 1,1,1,3,3,3
shows this is sharp. A Bezout witness records that t and g are coprime. -/
theorem gap_le_two (t g a b c d e f : ℤ) (positive : 0<g)
    (coprime : ∃ x y : ℤ, x*t+y*g=1)
    (zero : gram (t+g*a) (t+g*b) (t+g*c) (t+g*d) (t+g*e) (t+g*f)=0) : g ≤ 2 := by
  obtain ⟨x,y,bez⟩ := coprime
  obtain ⟨w,hw⟩ := congruence t g a b c d e f
  rw [zero] at hw
  have cubic : 4*t^3 = g*(-w) := by linarith only [hw]
  have div : g ∣ (4:ℤ) := by
    refine ⟨-w*x^3 + 4*y*(3*(x*t)^2+3*(x*t)*(y*g)+(y*g)^2),?_⟩
    calc
      (4:ℤ) = 4*(x*t+y*g)^3 := by rw [bez]; norm_num
      _ = (4*t^3)*x^3 + g*(4*y*(3*(x*t)^2+3*(x*t)*(y*g)+(y*g)^2)) := by ring
      _ = _ := by rw [cubic]; ring
  have upper : g ≤ 4 := Int.le_of_dvd (by decide) div
  by_contra! high
  have vals : g=3 ∨ g=4 := by omega
  rcases vals with rfl | rfl
  · norm_num at div
  · have odd : ∃ u : ℤ, t=2*u+1 := by
      by_cases even : t%2=0
      · have eq : t=2*(t/2) := by omega
        have bad : 2*(x*(t/2)+2*y)=1 := calc
          _ = x*(2*(t/2))+y*4 := by ring
          _ = 1 := by rw [← eq]; exact bez
        omega
      · exact ⟨t/2,by omega⟩
    obtain ⟨u,rfl⟩ := odd
    exact GramOddResidues.obstruction u a b c d e f zero

theorem sharp : gram (1:ℤ) 1 1 3 3 3 = 0 := by norm_num [gram]

end Erdos132.PrimitiveGramGaps
#print axioms Erdos132.PrimitiveGramGaps.congruence
#print axioms Erdos132.PrimitiveGramGaps.gap_le_two
#print axioms Erdos132.PrimitiveGramGaps.sharp
