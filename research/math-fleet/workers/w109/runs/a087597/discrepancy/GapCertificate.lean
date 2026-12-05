import Init

namespace A087597.GapCertificate

def numerator : Int := 137269
def denominator : Int := 1373010

def weight (b : Nat) : Int :=
  max (11 * denominator * (b + 1 : Int) - 10 * numerator)
      (11 * denominator * (10 - (b : Int)) - 100 * numerator)

def digits : List Nat := List.range 10

def edge (b a : Nat) : Nat := Int.natAbs ((b : Int) - (a : Int))

def chains : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 24, 36, 48, 124, 248, 1248]

def transitionValid (b a : Nat) : Bool := decide
  (110 * (denominator * (edge b a : Int) - numerator * (a : Int)) + weight a ≤ 10 * weight b)

-- At a zero-discrepancy prefix c, its digit difference value is c/10.
def exitValid (c a : Nat) : Bool :=
  let m := 10 * c + a
  let d := 10 * (c / 10) + edge (c % 10) a
  decide (d ≥ m / 10 ∨ 110 * (denominator * (d : Int) - numerator * (m : Int)) + weight a ≤ 0)

theorem weights_positive : digits.all (fun b => decide (0 < weight b)) = true := by decide

theorem transition_certificate :
    digits.all (fun b => digits.all (transitionValid b)) = true := by decide

theorem first_exit_certificate :
    chains.all (fun c => digits.all (exitValid c)) = true := by decide

theorem chain_certificate :
    chains.all (fun c => decide (denominator * (c / 10 : Nat) < numerator * (c : Int))) = true := by decide

theorem sharp_tail_arithmetic :
    (12479 * 11 : Nat) * 1373010 = 137269 * (137301 * 10) := by decide

#print axioms weights_positive
#print axioms transition_certificate
#print axioms first_exit_certificate
#print axioms chain_certificate
#print axioms sharp_tail_arithmetic

end A087597.GapCertificate
