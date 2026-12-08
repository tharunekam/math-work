prelude
import Init.Omega
import Init.Data.Nat.Lemmas

/-! The carry and block-length part of Cilleruelo's construction of infinite
Sidon sequences, Advances in Mathematics 255 (2014), 474–486, Proposition 2.
All arrays are indexed from zero, and an active block has length k. -/
namespace DenseSidon.MixedRadix

def encode (base digit : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => digit 0 + base 0 * encode (fun i => base (i+1)) (fun i => digit (i+1)) n

theorem encode_add (base f g : Nat → Nat) (n : Nat) :
    encode base (fun j => f j + g j) n = encode base f n + encode base g n := by
  induction n generalizing base f g with
  | zero => rfl
  | succ n ih =>
    simp only [encode]
    rw [ih (fun i => base (i+1)) (fun i => f (i+1)) (fun i => g (i+1)),Nat.mul_add]
    omega

private theorem digit_division {b x y r s : Nat} (hx : x < b) (hy : y < b)
    (eq : x+b*r=y+b*s) : x=y ∧ r=s := by
  have rs : r=s := by
    by_cases l : r < s
    · have h := Nat.mul_le_mul_left b (show r+1 ≤ s by omega)
      rw [Nat.mul_succ] at h
      omega
    · by_cases l' : s < r
      · have h := Nat.mul_le_mul_left b (show s+1 ≤ r by omega)
        rw [Nat.mul_succ] at h
        omega
      · omega
  exact ⟨by rw [rs] at eq; omega,rs⟩

theorem digits_unique (base f g : Nat → Nat) (n : Nat)
    (hf : ∀ j, j<n → f j < base j) (hg : ∀ j, j<n → g j < base j)
    (eq : encode base f n = encode base g n) : ∀ j, j<n → f j = g j := by
  induction n generalizing base f g with
  | zero => intro j h; omega
  | succ n ih =>
    have h := digit_division (hf 0 (by omega)) (hg 0 (by omega)) (show
      f 0 + base 0 * encode (fun j => base (j+1)) (fun j => f (j+1)) n =
      g 0 + base 0 * encode (fun j => base (j+1)) (fun j => g (j+1)) n from eq)
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j =>
      exact ih (fun i => base (i+1)) (fun i => f (i+1)) (fun i => g (i+1))
        (fun i hi => hf (i+1) (by omega)) (fun i hi => hg (i+1) (by omega))
        h.2 j (by omega)

def block (q d : Nat → Nat) (k : Nat) : Prop :=
  (∀ j, j<k → q j < d j ∧ d j < 2*q j) ∧ ∀ j, k≤j → d j=0

theorem occupancy {q a b : Nat → Nat} {s t j : Nat}
    (ha : block q a s) (hb : block q b t) (hq : 0 < q j) :
    (q j < a j+b j ↔ j<s ∨ j<t) ∧
    (2*q j < a j+b j ↔ j<s ∧ j<t) ∧ a j + b j < 4*q j := by
  by_cases h : j < s
  · have x := ha.1 j h
    by_cases i : j < t
    · have y := hb.1 j i; omega
    · have y := hb.2 j (by omega); omega
  · have x := ha.2 j (by omega)
    by_cases i : j < t
    · have y := hb.1 j i; omega
    · have y := hb.2 j (by omega); omega

/-- Equal sums of two well-formed codewords have the same two block lengths. -/
theorem equal_sum_lengths (q a b c d : Nat → Nat) (n s t u v : Nat)
    (hq : ∀ j, 0 < q j) (hs : s≤t) (hu : u≤v) (ht : t≤n) (hv : v≤n)
    (ha : block q a s) (hb : block q b t) (hc : block q c u) (hd : block q d v)
    (eq : encode (fun j => 4*q j) a n + encode (fun j => 4*q j) b n =
      encode (fun j => 4*q j) c n + encode (fun j => 4*q j) d n) : s=u ∧ t=v := by
  rw [← encode_add, ← encode_add] at eq
  have dig := digits_unique _ _ _ n (fun j _ => (occupancy ha hb (hq j)).2.2)
    (fun j _ => (occupancy hc hd (hq j)).2.2) eq
  have limits (j : Nat) (hj : j<n) : (j<s ↔ j<u) ∧ (j<t ↔ j<v) := by
    have left := occupancy ha hb (hq j)
    have right := occupancy hc hd (hq j)
    have same := dig j hj
    omega
  constructor
  · by_cases x : s<u
    · have both := limits s (by omega); omega
    · by_cases y : u<s
      · have both := limits u (by omega); omega
      · omega
  · by_cases x : t<v
    · have both := limits t (by omega); omega
    · by_cases y : v<t
      · have both := limits v (by omega); omega
      · omega

/-- At rational density exponent 8/21 the two square-length inequalities of
Cilleruelo's Proposition 2 cannot both hold. Here X,Y are the squared lengths. -/
theorem excluded_scale_eight_twenty_one (X Y : Nat) (lower : 13*X < 21*Y)
    (upper : 13*Y < 8*X) : False := by omega

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.equal_sum_lengths
#print axioms DenseSidon.MixedRadix.excluded_scale_eight_twenty_one
