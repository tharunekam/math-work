import DiscrepancyCore

/-! Summation of the Rule 30 pair-balance laws over a finite rectangle. -/

namespace Rule30Frequency

theorem sign_bounds (b : Bool) : -1 ≤ sign b ∧ sign b ≤ 1 := by
  cases b <;> decide

theorem prefix_bounds (f : Nat → Int) (hf : ∀ t, -1 ≤ f t ∧ f t ≤ 1) (n : Nat) :
    -(n : Int) ≤ signedPrefix f n ∧ signedPrefix f n ≤ (n : Int) := by
  induction n with
  | zero => simp [signedPrefix]
  | succ n ih =>
    have h := hf n
    simp only [signedPrefix]
    omega

theorem alternating_double_add (f g : Int → Int) (k : Nat) (i : Int) :
    alternating (fun j => 2 * f j + g j) k i =
      2 * alternating f k i + alternating g k i := by
  induction k generalizing i with
  | zero => simp [alternating]
  | succ k ih =>
    simp only [alternating]
    rw [ih]
    omega

theorem alternating_bounds (g : Int → Int) (hg : ∀ j, -2 ≤ g j ∧ g j ≤ 2)
    (k : Nat) (i : Int) :
    -2 * (k : Int) ≤ alternating g k i ∧ alternating g k i ≤ 2 * (k : Int) := by
  induction k generalizing i with
  | zero => simp [alternating]
  | succ k ih =>
    have h := hg i
    have hi := ih (i - 1)
    simp only [alternating]
    omega

/-- A sum of signed 100-minus-000 counts over a spacetime rectangle is bounded by its
height plus its even width. The rectangle may start at any time by translating the orbit. -/
theorem pattern_perimeter (row : Nat → Int → Bool)
    (update : ∀ t j, row (t + 1) j = xor (row t (j - 1)) (row t j || row t (j + 1)))
    (n width : Nat) (i : Int) :
    let activity := fun j =>
      signedPrefix (fun t => signed00 (row t (j - 1)) (row t j) (row t (j + 1))) n
    -((n : Int) + 2 * (width : Int)) ≤ alternating activity (2 * width) i ∧
      alternating activity (2 * width) i ≤ (n : Int) + 2 * (width : Int) := by
  let activity := fun j =>
    signedPrefix (fun t => signed00 (row t (j - 1)) (row t j) (row t (j + 1))) n
  let endpoint := fun j => sign (row 0 j) - sign (row n j)
  change -((n : Int) + 2 * (width : Int)) ≤ alternating activity (2 * width) i ∧
    alternating activity (2 * width) i ≤ (n : Int) + 2 * (width : Int)
  have endpointBounds (j : Int) : -2 ≤ endpoint j ∧ endpoint j ≤ 2 := by
    have a := sign_bounds (row 0 j)
    have b := sign_bounds (row n j)
    dsimp [endpoint]
    omega
  have hp (j : Int) :
      signedPrefix (fun t => sign (row t j)) n + signedPrefix (fun t => sign (row t (j - 1))) n =
        2 * activity j + endpoint j := by
    have hp' := prefix_balance row update n j
    dsimp only [activity, endpoint]
    omega
  have h := alternating_pair (fun j => signedPrefix (fun t => sign (row t j)) n)
    (fun j => 2 * activity j + endpoint j) hp width i
  rw [alternating_double_add] at h
  have hleft := prefix_bounds (fun t => sign (row t i)) (fun t => sign_bounds _) n
  have hright := prefix_bounds (fun t => sign (row t (i - (2 * width : Nat))))
    (fun t => sign_bounds _) n
  have hedge := alternating_bounds endpoint endpointBounds (2 * width) i
  omega

end Rule30Frequency

#print axioms Rule30Frequency.pattern_perimeter
