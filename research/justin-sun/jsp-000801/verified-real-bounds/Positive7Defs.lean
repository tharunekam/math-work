module
public import Mathlib.Data.Int.Basic

@[expose] public section
namespace JSP801.PositiveSeven
def FourCollision (a b c d : ℤ) : Prop :=
  a+b=c ∨ a+b=d ∨ a+c=d ∨ b+c=d ∨ a+d=b+c ∨ a+b+c=d

def EveryFourCollides (x : Fin 7 → ℤ) : Prop :=
  ∀ i j k l : Fin 7, i<j → j<k → k<l → FourCollision (x i) (x j) (x k) (x l)

structure Ordered (x : Fin 7 → ℤ) : Prop where
  positive : 0 < x 0
  h01 : x 0 < x 1
  h12 : x 1 < x 2
  h23 : x 2 < x 3
  h34 : x 3 < x 4
  h45 : x 4 < x 5
  h56 : x 5 < x 6
end JSP801.PositiveSeven
