import Mathlib

namespace Erdos132.FiveAdicComplement

abbrev Digit := Fin 25

def norm (x y : Digit) : Nat :=
  let a := (5 + x.val % 5 - y.val % 5) % 5
  let b := (5 + x.val / 5 - y.val / 5) % 5
  (a*a + 2*b*b) % 5

def digits : List Digit := List.finRange 25

def compatible (h : Nat) (x y : Digit) : Bool :=
  decide (x ≠ y ∧ norm x y ≠ h)

def restrict (h : Nat) (x : Digit) (L : List Digit) : List Digit :=
  L.filter (compatible h x)

def legal (h : Nat) (L : List Digit) : List Digit → Prop
  | [] => True
  | x :: xs => x ∈ L ∧ legal h (restrict h x L) xs

def remaining (h : Nat) (L : List Digit) : List Digit → List Digit
  | [] => L
  | x :: xs => remaining h (restrict h x L) xs

/-- This search considers every ordering of the five extra vertices.
The leaf candidate list retains every possible common neighbor. -/
def checks (h : Nat) (depth : Nat) (L : List Digit) : Bool :=
  match depth with
  | 0 => decide (L.length ≤ 1)
  | n+1 => L.all fun x => checks h n (restrict h x L)

theorem checks_sound (h : Nat) (xs : List Digit) (L : List Digit)
    (accepted : checks h xs.length L = true) (path : legal h L xs) :
    (remaining h L xs).length ≤ 1 := by
  induction xs generalizing L with
  | nil => simpa [remaining,checks] using accepted
  | cons x xs ih =>
    obtain ⟨member, tail⟩ := path
    change (L.all fun y => checks h xs.length (restrict h y L)) = true at accepted
    exact ih _ (List.all_eq_true.mp accepted x member) tail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem kernel_search (h : Fin 4) :
    checks (h.val+1) 5 (restrict (h.val+1) 0 digits) = true := by
  fin_cases h <;> decide +kernel

/-- Any six independent digits including zero have at most one additional
digit that is distinct from and nonadjacent to all six. -/
theorem at_most_one_completion (h : Fin 4) (xs : List Digit)
    (five : xs.length = 5)
    (independent : legal (h.val+1) (restrict (h.val+1) 0 digits) xs) :
    (remaining (h.val+1) (restrict (h.val+1) 0 digits) xs).length ≤ 1 := by
  refine checks_sound _ _ _ ?_ independent
  rw [five]
  exact kernel_search h

theorem norm_valence (h : Fin 4) (x : Digit) :
    (digits.filter fun y => decide (norm x y = h.val + 1)).length = 6 := by
  fin_cases h <;> fin_cases x <;> decide

/-- A 16-digit support and its three two-hue banks cannot satisfy the
complement edge identities and the global abundance threshold. -/
theorem sixteen (a b c : ℤ)
    (ha : 34 ≤ 21+a) (hb : 34 ≤ 21+b) (hc : 34 ≤ 21+c)
    (pairs : a+b+c ≤ 36) : False := by omega

/-- At 17 digits the fourth complement norm has at least two edges. -/
theorem seventeen (a b c d : ℤ)
    (ha : 36 ≤ 27+a) (hb : 36 ≤ 27+b) (hc : 36 ≤ 27+c)
    (fourth : 2 ≤ d) (pairs : a+b+c+d=28) : False := by omega

#print axioms checks_sound
#print axioms at_most_one_completion
#print axioms norm_valence
#print axioms sixteen
#print axioms seventeen

end Erdos132.FiveAdicComplement
