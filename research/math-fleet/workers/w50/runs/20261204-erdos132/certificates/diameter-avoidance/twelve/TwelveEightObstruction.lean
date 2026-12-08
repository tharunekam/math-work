import ElevenEightRootLinks
import Mathlib

namespace Erdos132.TwelveEightObstruction
open Erdos132.ElevenEightRootLinks

def obstructed (q : Chart) (a b c d : Nat) : Bool :=
  decide (a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d ∨
    gram q*q.fresh<link q a b ∨ gram q*q.fresh<link q a c ∨ gram q*q.fresh<link q a d ∨
    gram q*q.fresh<link q b c ∨ gram q*q.fresh<link q b d ∨ gram q*q.fresh<link q c d)

def checkFour (q : Chart) : Bool :=
  q.arms.all fun a=>q.arms.all fun b=>q.arms.all fun c=>q.arms.all fun d=>obstructed q a b c d

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem verified : charts.all checkFour=true := by decide +kernel

theorem impossible {q : Chart} (member : q∈charts) {w : Fin 4→Nat}
    (inside : ∀i,w i∈q.arms) (injective : Function.Injective w)
    (cap : ∀i j : Fin 4,i≠j → link q (w i) (w j)≤gram q*q.fresh) : False := by
  have qok := List.all_eq_true.mp verified q member
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp qok (w 0) (inside 0)) (w 1) (inside 1)) (w 2) (inside 2)) (w 3) (inside 3)
  have n01 := injective.ne (show (0:Fin 4)≠1 by decide)
  have n02 := injective.ne (show (0:Fin 4)≠2 by decide)
  have n03 := injective.ne (show (0:Fin 4)≠3 by decide)
  have n12 := injective.ne (show (1:Fin 4)≠2 by decide)
  have n13 := injective.ne (show (1:Fin 4)≠3 by decide)
  have n23 := injective.ne (show (2:Fin 4)≠3 by decide)
  have c01 := not_lt_of_ge (cap 0 1 (by decide))
  have c02 := not_lt_of_ge (cap 0 2 (by decide))
  have c03 := not_lt_of_ge (cap 0 3 (by decide))
  have c12 := not_lt_of_ge (cap 1 2 (by decide))
  have c13 := not_lt_of_ge (cap 1 3 (by decide))
  have c23 := not_lt_of_ge (cap 2 3 (by decide))
  simp [obstructed,n01,n02,n03,n12,n13,n23,c01,c02,c03,c12,c13,c23] at ok

end Erdos132.TwelveEightObstruction
#print axioms Erdos132.TwelveEightObstruction.verified
#print axioms Erdos132.TwelveEightObstruction.impossible
