import Std.Tactic

namespace Rule30Frequency

def sign (b : Bool) : Int := if b then 1 else -1

/-- Signed excess of the word 100 over 000 at the indicated update window. -/
def signed00 (left middle right : Bool) : Int :=
  if middle || right then 0 else sign left

def signedPrefix (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => signedPrefix f n + f n

theorem local_balance (left middle right : Bool) :
    sign (xor left (middle || right)) + sign left =
      2 * signed00 left middle right := by
  cases left <;> cases middle <;> cases right <;> decide

/-- Finite balance on a vertical strip of width two. Both endpoints are retained. -/
theorem prefix_balance (row : Nat → Int → Bool)
    (update : ∀ t i, row (t + 1) i = xor (row t (i - 1)) (row t i || row t (i + 1)))
    (n : Nat) (i : Int) :
    signedPrefix (fun t => sign (row t i)) n + signedPrefix (fun t => sign (row t (i - 1))) n =
      2 * signedPrefix (fun t => signed00 (row t (i - 1)) (row t i) (row t (i + 1))) n +
        sign (row 0 i) - sign (row n i) := by
  induction n with
  | zero => simp [signedPrefix]
  | succ n ih =>
    have h := local_balance (row n (i - 1)) (row n i) (row n (i + 1))
    rw [← update n i] at h
    simp only [signedPrefix]
    omega

/-- Alternating sum along a spatial segment, starting at its right endpoint. -/
def alternating (f : Int → Int) : Nat → Int → Int
  | 0, _ => 0
  | k + 1, i => f i - alternating f k (i - 1)

theorem alternating_pair (f : Int → Int) (d : Int → Int)
    (h : ∀ j, f j + f (j - 1) = d j) (k : Nat) (i : Int) :
    alternating d (2 * k) i = f i - f (i - (2 * k : Nat)) := by
  induction k generalizing i with
  | zero => simp [alternating]
  | succ k ih =>
    have h0 := h i
    have h1 := h (i - 1)
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [alternating]
    rw [ih]
    have hindex : i - 1 - 1 - ((2 * k : Nat) : Int) = i - ((2 * k + 1 + 1 : Nat) : Int) := by omega
    rw [hindex]
    omega

end Rule30Frequency

#print axioms Rule30Frequency.local_balance
#print axioms Rule30Frequency.prefix_balance
#print axioms Rule30Frequency.alternating_pair
