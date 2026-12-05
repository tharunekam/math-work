import Init

/-! Explicit proper-divisor witnesses for the 167772161 exceptional-prime argument. -/
namespace Erdos1052Phantom167772161

def z : Nat := 167772161

def stemDivisors : List Nat := [1,19,31,223,589,4237,6913,131347]

def factors : List (List Nat) :=
  [[3,1483,3,5,3,85121,3,5,3,7,3,5,3],
   [3,5,3,29,3,5,3],
   [3,23,3,5,3,258253,3],
   [3,557,3,13,3,373,3],
   [3,5,3,7,3,5,3],
   [3,11,3,31,3,7,3],
   [3,7,3,179,3,5954939,3],
   [3,13,3,389,3,11,3]]

theorem all_factors_checked (i : Fin 8) (k : Fin 13)
    (valid : i.val = 0 ∨ k.val < 7) :
    let d := stemDivisors[i.val]!
    let p := 2 ^ (k.val + 1) * z * d - 1
    let f := (factors[i.val]!)[k.val]!
    1 < f ∧ f < p ∧ p % f = 0 := by
  revert valid k i
  decide +kernel

#print axioms all_factors_checked
def scaledTail : Rat :=
  (101 / 100 : Rat) * (275 / 131072) +
  (201 / 100 : Rat) *
    (1 / 8192 + 1 / (167772161 - 1) +
      (1 / 19 + 1 / 31 + 1 / 223 + 1 / 589 + 1 / 4237 + 1 / 6913 + 1 / 131347) / 256)

theorem stem_mass :
    (4 / 3 : Rat) * (6 / 5) * (8 / 7) * (20 / 19) * (32 / 31) * (224 / 223)
      = 262144 / 131347 := by decide +kernel

theorem available_mass : 2 / (262144 / 131347 : Rat) - 1 = 275 / 131072 := by
  decide +kernel

theorem tail_small : scaledTail < 1 / 300 := by decide +kernel

theorem remaining_gap :
    2 - 1 / 17645000000 <
    (2 : Rat) * (1 - 1 / (300 * 167772161)) /
      ((1 + 1 / 2 ^ 64) * (1 + 1 / 167772161 ^ 2)) := by decide +kernel

#print axioms stem_mass
#print axioms available_mass
#print axioms tail_small
#print axioms remaining_gap
end Erdos1052Phantom167772161
