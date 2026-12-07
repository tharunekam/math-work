import SignedRadix

namespace Erdos132.SignedRadix

def addAt : Nat → Int → List Int → List Int
  | 0,c,[] => [c]
  | 0,c,h::t => (h+c)::t
  | n+1,c,[] => 0::addAt n c []
  | n+1,c,h::t => h::addAt n c t

def l1 : List Int → Nat
  | [] => 0
  | h::t => h.natAbs+l1 t

theorem norm_digit {z : Int} {xs : List Int} (hz : z∈xs) : z.natAbs≤l1 xs := by
  induction xs with
  | nil => simp at hz
  | cons a t ih =>
    change z.natAbs≤a.natAbs+l1 t
    rcases List.mem_cons.mp hz with h|h
    · rw [h]
      omega
    · have := ih h
      omega

theorem addAt_norm (n : Nat) (c : Int) (xs : List Int) :
    l1 (addAt n c xs)≤l1 xs+c.natAbs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [addAt,l1]
    | cons h t =>
      have := Int.natAbs_add_le h c
      simp only [addAt,l1]
      omega
  | succ n ih =>
    cases xs with
    | nil => simpa [addAt,l1] using ih []
    | cons h t =>
      have := ih t
      simp only [addAt,l1]
      omega

theorem addAt_value (b : Int) (n : Nat) (c : Int) (xs : List Int) :
    horner b (addAt n c xs)=horner b xs+c*b^n := by
  induction n generalizing xs with
  | zero =>
    cases xs <;> simp [addAt,horner,Int.add_assoc,Int.add_comm,Int.add_left_comm]
  | succ n ih =>
    cases xs <;> simp [addAt,horner,ih,Int.pow_succ,Int.mul_add,Int.mul_assoc,
        Int.mul_comm,Int.mul_left_comm,Int.add_assoc,Int.add_comm,Int.add_left_comm]

abbrev Terms := List (Nat × Int)

def collect : Terms → List Int
  | [] => []
  | (n,c)::t => addAt n c (collect t)

def totalNorm : Terms → Nat
  | [] => 0
  | (_,c)::t => c.natAbs+totalNorm t

def fingerprint (b : Int) : Terms → Int
  | [] => 0
  | (n,c)::t => c*b^n+fingerprint b t

theorem collect_norm (s : Terms) : l1 (collect s)≤totalNorm s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons t s ih =>
    obtain ⟨n,c⟩ := t
    have h := addAt_norm n c (collect s)
    change l1 (addAt n c (collect s))≤c.natAbs+totalNorm s
    omega

theorem collect_value (b : Int) (s : Terms) :
    horner b (collect s)=fingerprint b s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    obtain ⟨n,c⟩ := t
    simp only [collect,fingerprint,addAt_value,ih,Int.add_comm (fingerprint b s)]

/-- Terms may repeat their exponent and may have either sign. If the sum
of the absolute coefficients is below the radix, the exact numerical
fingerprint detects the zero polynomial. -/
theorem fingerprint_zero (b : Int) (s : Terms)
    (small : totalNorm s<b.natAbs) (zero : fingerprint b s=0) :
    ∀ c∈collect s,c=0 := by
  apply digits_zero b
  · intro c hc
    exact Nat.lt_of_le_of_lt (Nat.le_trans (norm_digit hc) (collect_norm s)) small
  · exact (collect_value b s).trans zero

end Erdos132.SignedRadix
#print axioms Erdos132.SignedRadix.collect_norm
#print axioms Erdos132.SignedRadix.collect_value
#print axioms Erdos132.SignedRadix.fingerprint_zero
