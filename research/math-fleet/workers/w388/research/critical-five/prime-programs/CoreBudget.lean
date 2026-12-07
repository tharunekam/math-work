prelude
import Init.Core

/-! Finite arithmetic flags for the seven fixed signed patterns. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace W388CorePattern

structure Tap where
  plus : Bool
  mag : Nat

structure Band where
  lo : Nat
  hi : Nat
  cost : Nat
  top : Nat
  taps : List Tap

def table : List Band :=
  (List.cons (Band.mk 5 11 1 5 (List.cons (Tap.mk true 5) (List.cons (Tap.mk false 5) List.nil))) (List.cons (Band.mk 15 19 2 15 (List.cons (Tap.mk true 15) (List.cons (Tap.mk true 5) (List.cons (Tap.mk false 15) List.nil)))) (List.cons (Band.mk 20 29 3 20 (List.cons (Tap.mk true 20) (List.cons (Tap.mk true 10) (List.cons (Tap.mk false 10) (List.cons (Tap.mk false 20) List.nil))))) (List.cons (Band.mk 35 41 5 35 (List.cons (Tap.mk true 35) (List.cons (Tap.mk true 25) (List.cons (Tap.mk true 5) (List.cons (Tap.mk false 5) (List.cons (Tap.mk false 25) (List.cons (Tap.mk false 35) List.nil))))))) (List.cons (Band.mk 45 50 6 45 (List.cons (Tap.mk true 45) (List.cons (Tap.mk true 35) (List.cons (Tap.mk true 15) (List.cons (Tap.mk true 5) (List.cons (Tap.mk false 15) (List.cons (Tap.mk false 25) (List.cons (Tap.mk false 45) List.nil)))))))) (List.cons (Band.mk 50 59 6 50 (List.cons (Tap.mk true 50) (List.cons (Tap.mk true 40) (List.cons (Tap.mk true 20) (List.cons (Tap.mk true 10) (List.cons (Tap.mk false 10) (List.cons (Tap.mk false 20) (List.cons (Tap.mk false 40) (List.cons (Tap.mk false 50) List.nil))))))))) (List.cons (Band.mk 59 61 7 50 (List.cons (Tap.mk true 50) (List.cons (Tap.mk true 40) (List.cons (Tap.mk true 20) (List.cons (Tap.mk true 10) (List.cons (Tap.mk false 10) (List.cons (Tap.mk false 20) (List.cons (Tap.mk false 40) (List.cons (Tap.mk false 50) List.nil))))))))) List.nil)))))))

def sumBy (f : α → Nat) : List α → Nat
  | List.nil => 0
  | List.cons a as => f a + sumBy f as

def scale : Nat := 5634437123700

def gain : Nat := sumBy (fun b => ((scale/b.lo)-(scale/b.hi)) *
  (sumBy (fun _ => 1) b.taps-b.cost)) table

/-- The seven per-band computed gains share this exact positive denominator. -/
theorem gain_total : gain = 854766930659 := rfl

/-- This positive integer slack is equivalent to the proposed slope exceeding 47/100. -/
theorem positive_margin : 100*2*scale = 47*5*(scale-gain) + 3664929375365 := rfl

#print axioms gain_total
#print axioms positive_margin
end W388CorePattern
