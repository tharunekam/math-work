module
import Init
public section
namespace MathFleet.W406.SubsetCore

def product : List Nat → Nat
  | [] => 1
  | f :: fs => f * product fs

/-- A subset whose multiplicative weight is above the bound has no admissible positive extension. -/
def scan (upper : Nat) (test : Nat → List Nat → Bool) : List Nat → Nat → List Nat → Bool
  | [], seed, chosen => if seed ≤ upper then test seed chosen else true
  | f :: fs, seed, chosen =>
    if seed ≤ upper then
      scan upper test fs seed chosen && scan upper test fs (seed * f) (f :: chosen)
    else true

theorem sound (upper : Nat) (test : Nat → List Nat → Bool) {ys xs : List Nat}
    (sub : ys.Sublist xs) (seed : Nat) (chosen : List Nat) (pos : 0 < product ys)
    (bounded : seed * product ys ≤ upper) (ran : scan upper test xs seed chosen = true) :
    test (seed * product ys) (ys.reverse ++ chosen) = true := by
  induction sub generalizing seed chosen with
  | slnil =>
    have bound : seed ≤ upper := by simpa [product] using bounded
    simpa [scan,bound,product] using ran
  | cons f sub ih =>
    have base : seed ≤ upper := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) bounded
    have both := (Bool.and_eq_true_iff.mp (by simpa only [scan,if_pos base] using ran))
    exact ih seed chosen pos bounded both.1
  | @cons_cons tail xs f sub ih =>
    have base : seed ≤ upper := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) bounded
    have each := (Bool.and_eq_true_iff.mp (by simpa only [scan,if_pos base] using ran))
    have positive : 0 < product tail := by
      cases h : product tail with
      | zero => simp [product,h] at pos
      | succ n => exact Nat.zero_lt_succ _
    have next : (seed*f)*product tail ≤ upper := by simpa [Nat.mul_assoc,product] using bounded
    have hit := ih (seed*f) (f :: chosen) positive next each.2
    simpa [product,Nat.mul_assoc,List.reverse_cons,List.append_assoc] using hit

#print axioms sound
end MathFleet.W406.SubsetCore
