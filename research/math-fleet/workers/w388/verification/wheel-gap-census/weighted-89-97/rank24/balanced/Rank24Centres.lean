import Init

/-! The two rank-24 center residues and the first physical 236-gap witness.
The finite calculations use the kernel's integral gcd and decidability.
The arbitrary-translate theorem uses Euclidean invariance of gcd. -/
namespace Rank24Centres

def core : Nat := 6080178434649003314926397111010
def positiveLeft : Nat := 3121851365599257472275919489547
def reflectedLeft : Nat := 2958327069049745842650477621227
def firstWitness : Nat := 1963003848161734667233932086480911530

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem reflected_centres : (positiveLeft + 118) + (reflectedLeft + 118) = core := by decide

theorem positive_core :
    ∀ i : Fin 237, Nat.gcd core (positiveLeft + i.val) = 1 ↔
      i.val = 0 ∨ i.val = 116 ∨ i.val = 120 ∨ i.val = 236 := by decide

theorem reflected_core :
    ∀ i : Fin 237, Nat.gcd core (reflectedLeft + i.val) = 1 ↔
      i.val = 0 ∨ i.val = 116 ∨ i.val = 120 ∨ i.val = 236 := by decide

private theorem gcd_add_of_mod_eq {x y m : Nat} (eqn : x % m = y % m) (i : Nat) :
    Nat.gcd m (x+i) = Nat.gcd m (y+i) := by
  have he : (x+i) % m = (y+i) % m := calc
    (x+i) % m = (x % m + i % m) % m := Nat.add_mod x i m
    _ = (y % m + i % m) % m := congrArg (fun s => (s + i%m) % m) eqn
    _ = (y+i) % m := (Nat.add_mod y i m).symm
  exact (Nat.gcd_rec m (x+i)).trans
    ((congrArg (fun s => Nat.gcd s m) he).trans (Nat.gcd_rec m (y+i)).symm)

theorem translated_core (a : Nat)
    (phase : a % core = positiveLeft % core ∨ a % core = reflectedLeft % core)
    (i : Fin 237) : Nat.gcd core (a + i.val) = 1 ↔
      i.val = 0 ∨ i.val = 116 ∨ i.val = 120 ∨ i.val = 236 := by
  cases phase with
  | inl h => rw [gcd_add_of_mod_eq h]; exact positive_core i
  | inr h => rw [gcd_add_of_mod_eq h]; exact reflected_core i

theorem first_support : firstWitness = core * 499 * 647 := by decide

theorem first_witness :
    ∀ i : Fin 237, Nat.gcd firstWitness (reflectedLeft + i.val) = 1 ↔
      i.val = 0 ∨ i.val = 236 := by decide

end Rank24Centres

#print axioms Rank24Centres.reflected_centres
#print axioms Rank24Centres.positive_core
#print axioms Rank24Centres.reflected_core
#print axioms Rank24Centres.translated_core
#print axioms Rank24Centres.first_support
#print axioms Rank24Centres.first_witness
