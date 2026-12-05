import Init

namespace PellAffine

def x0 (t s : Int) := 14*t + 9 + 4*s
def b (t : Int) := 18*t + 11
def c (t : Int) := 1 + (t+1)*b t
def twiceY (t x : Int) :=
  (-198*t^2-283*t-101)*x + 324*t^3+504*t^2+205*t+9

theorem quadratic_factor (t x : Int) :
    4 * (1+x)*(1+b t*x)*(1+c t*x) - (twiceY t x)^2 =
      (x^2 - (28*t+18)*x + (36*t^2+28*t+1)) *
      ((18*t+11) * (-162*t^3+72*t^2*x-279*t^2+116*t*x-128*t+48*x-7)) := by
  dsimp [c,b,twiceY]
  grind

theorem conjugate_lies (t s : Int) (hs : s^2=10*t^2+14*t+5) :
    4*(1+x0 t s)*(1+b t*x0 t s)*(1+c t*x0 t s)=(twiceY t (x0 t s))^2 := by
  have q : (x0 t s)^2-(28*t+18)*(x0 t s)+(36*t^2+28*t+1)=0 := by
    unfold x0
    grind
  have h := quadratic_factor t (x0 t s)
  rw [q, Int.zero_mul] at h
  omega

theorem signed_input (t s : Int) (hs : s^2=10*t^2+14*t+5) :
    ∃ y : Int, (1+x0 t s)*(1+b t*x0 t s)*(1+c t*x0 t s)=y^2 := by
  let y := -2*(198*s*t^2+283*s*t+101*s+612*t^3+1310*t^2+939*t+225)
  have hy : twiceY t (x0 t s)=2*y := by
    dsimp [y,twiceY,x0]
    grind
  have h := conjugate_lies t s hs
  rw [hy] at h
  refine ⟨y, ?_⟩
  have cancel (u v w z : Int) (h : 4*u*v*w=(2*z)^2) : u*v*w=z^2 := by grind
  exact cancel _ _ _ _ h

theorem next_norm (X S : Int) (h : X^2-10*S^2 = -1) :
    (721*X+2280*S)^2-10*(228*X+721*S)^2 = -1 := by grind

end PellAffine

#print axioms PellAffine.signed_input
#print axioms PellAffine.next_norm
