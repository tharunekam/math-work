import Init.Data.Int.Lemmas

namespace W122.TwinPellFamilies

def L (t : Int) := 2*t*(2*t-1)*(4*t-3)
def a (t : Int) := 16*(4*t-3)
def b (t : Int) := L t*a t+1
def h (t : Int) := 4*L t-1

theorem firstA (t : Int) : 1+a t*(t-1)=(8*t-7)^2 := by unfold a; grind
theorem firstB (t : Int) : 1+b t*(t-1)=t*(32*t^2-48*t+17)^2 := by unfold b a L; grind
theorem firstH (t : Int) : 1+(h t)^2*(t-1)=t*(64*t^3-112*t^2+56*t-7)^2 := by unfold h L; grind
theorem secondB (t : Int) : 1+b t*(L t-1)=L t*(1+a t*(L t-1)) := by unfold b; grind
theorem secondH (t : Int) : 1+(h t)^2*(L t-1)=L t*(4*L t-3)^2 := by unfold h; grind

theorem mergeSquare (p q r s u v : Int) (hp : p=u^2) (hq : q=s*v^2) (hr : r=s) :
    p*q*r=(u*s*v)^2 := by grind

theorem mergeTwoSquares (p q r s u v w : Int) (hp : p=u^2) (hq : q=s*v^2) (hr : r=s*w^2) :
    p*q*r=(u*s*v*w)^2 := by grind

theorem secondSquare (p q r s w : Int) (hq : q=s*p) (hr : r=s*w^2) :
    p*q*r=(p*s*w)^2 := by grind

#print axioms firstA
#print axioms firstB
#print axioms firstH
#print axioms secondB
#print axioms secondH
#print axioms mergeSquare
#print axioms mergeTwoSquares
#print axioms secondSquare
end W122.TwinPellFamilies
