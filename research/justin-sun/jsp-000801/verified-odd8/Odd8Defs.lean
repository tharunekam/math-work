module
public import Mathlib.Data.Int.Basic

@[expose] public section
namespace JSP801.OddEight

/-- The two possible four-term relations on each sorted four-subset. -/
def FiveCollision (a b c d e : ℤ) : Prop :=
  a+d=b+c ∨ a+b+c=d ∨ a+e=b+c ∨ a+b+c=e ∨ a+e=b+d ∨ a+b+d=e ∨
  a+e=c+d ∨ a+c+d=e ∨ b+e=c+d ∨ b+c+d=e

def EveryFiveCollides (x : Fin 8 → ℤ) : Prop :=
  ∀ i j k l m : Fin 8, i < j → j < k → k < l → l < m →
    FiveCollision (x i) (x j) (x k) (x l) (x m)

structure Ordered (x : Fin 8 → ℤ) : Prop where
  positive : 0 < x 0
  h01 : x 0 < x 1
  h12 : x 1 < x 2
  h23 : x 2 < x 3
  h34 : x 3 < x 4
  h45 : x 4 < x 5
  h56 : x 5 < x 6
  h67 : x 6 < x 7
  odd : ∀ i, x i % 2 = 1
end JSP801.OddEight
