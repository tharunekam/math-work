import Init

namespace SixInputs.PolynomialFour

def middleS (x z : Int) := 1 + x*(z+2)
def lastS (x z : Int) := 1 + x*(z+1)*(z^3+3*z^2+2*z-1)
def middleA (x z : Int) := 1 + x*(z^2-3*z+1)
def lastA (x z : Int) := 1 + x*(z^3-7*z^2+13*z-3)

theorem resultantS (x z : Int) :
    (x^2+x+1)*(x^2+3*x+1) = x^3*lastS x z -
      (x^3*z^3+2*x^3*z^2+x^3*z-x^3-x^2*z^2-x^2+x*z-2*x-1)*middleS x z := by
  simp only [lastS,middleS]
  grind only

theorem resultantA (x z : Int) :
    x^3+7*x^2+11*x+1 = x*(x+z+2)*lastA x z -
      (x^2*z-4*x^2+x*z^2-2*x*z-8*x-1)*middleA x z := by
  simp only [lastA,middleA]
  grind only

private theorem common (p f g r s t : Int) (hf:p∣f) (hg:p∣g) (h:r=s*g-t*f) : p∣r := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨s*v-t*u,by rw [h,hv,hu]; grind only⟩

theorem commonS (p x z : Int) (hf:p∣middleS x z) (hg:p∣lastS x z) :
    p∣(x^2+x+1)*(x^2+3*x+1) := common _ _ _ _ _ _ hf hg (resultantS x z)

theorem commonA (p x z : Int) (hf:p∣middleA x z) (hg:p∣lastA x z) :
    p∣x^3+7*x^2+11*x+1 := common _ _ _ _ _ _ hf hg (resultantA x z)

theorem projectS (x k d u : Int) (h : middleS x (k^2)=d*u^2) :
    (d*u)^2-(d*x)*k^2 = d*(2*x+1) := by
  unfold middleS at h
  grind only

theorem projectA (x k d u : Int) (h : middleA x (k^2)=d*u^2) :
    (2*d*u)^2-(d*x)*(2*k^2-3)^2 = d*(4-5*x) := by
  unfold middleA at h
  grind only

#print axioms commonS
#print axioms commonA
#print axioms projectS
#print axioms projectA
end SixInputs.PolynomialFour
