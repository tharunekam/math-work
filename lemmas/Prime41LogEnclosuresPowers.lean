prelude
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Lemmas

/-!
# Integer power bounds for the three base-two logarithm cells

For a numerator `a`, denominator `b` and simultaneous binary prefixes `n,e`,
the computation brackets `a^n / (b^n * 2^e)` by integer mantissas at a fixed
scale. Each next pair of bits squares that ratio and multiplies by a small
rational factor. The kernel evaluates only the rounded mantissas and the
prefix exponents. The soundness proof treats the full powers symbolically.
-/

namespace Erdos1052.Prime41LogEnclosures

private structure Row where
  n : Nat
  e : Nat
  lo : Nat
  hi : Nat

private def valid (f a b : Nat) (s : Row) : Prop :=
  s.lo * (b ^ s.n * 2 ^ s.e) ≤ f * a ^ s.n ∧
  f * a ^ s.n ≤ s.hi * (b ^ s.n * 2 ^ s.e)

private def advance (f a b i j : Nat) (s : Row) : Row :=
  let p := a ^ i
  let q := b ^ i * 2 ^ j
  ⟨s.n + s.n + i, s.e + s.e + j,
   (s.lo * s.lo * p) / (f * q),
   (s.hi * s.hi * p) / (f * q) + 1⟩

private def prefixes (f a b : Nat) : Nat → Nat → Nat → Row
  | 0, _, _ => ⟨0, 0, f, f⟩
  | k + 1, n, e =>
    advance f a b (n % 2) (e % 2) (prefixes f a b k (n / 2) (e / 2))

private theorem scaled_square {f p q x y l u l' u' : Nat} (hf : 0 < f)
    (hl : l * y ≤ f * x) (hu : f * x ≤ u * y)
    (hd : l' * (f * q) ≤ l * l * p) (he : u * u * p ≤ (f * q) * u') :
    l' * (y * y * q) ≤ f * (x * x * p) ∧
    f * (x * x * p) ≤ u' * (y * y * q) := by
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := f) _ hf
    calc
      f * (l' * (y * y * q)) = (l' * (f * q)) * (y * y) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (l * l * p) * (y * y) := Nat.mul_le_mul_right _ hd
      _ = ((l * y) * (l * y)) * p := by simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((f * x) * (f * x)) * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hl)
      _ = f * (f * (x * x * p)) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
  · apply Nat.le_of_mul_le_mul_left (c := f) _ hf
    calc
      f * (f * (x * x * p)) = ((f * x) * (f * x)) * p := by simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((u * y) * (u * y)) * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hu)
      _ = (u * u * p) * (y * y) := by simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((f * q) * u') * (y * y) := Nat.mul_le_mul_right _ he
      _ = f * (u' * (y * y * q)) := by simp only [Nat.mul_comm, Nat.mul_left_comm]

private theorem advance_valid {f a b : Nat} (hf : 0 < f) (hb : 0 < b)
    (i j : Nat) (s : Row) (h : valid f a b s) : valid f a b (advance f a b i j s) := by
  have hq : 0 < b ^ i * 2 ^ j := Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos (by decide))
  have hden := Nat.mul_pos hf hq
  have lower := Nat.div_mul_le_self (s.lo * s.lo * a ^ i) (f * (b ^ i * 2 ^ j))
  have upper := Nat.le_of_lt (Nat.lt_mul_div_succ (s.hi * s.hi * a ^ i) hden)
  have bounds := scaled_square hf h.1 h.2 lower upper
  have ystep : b ^ (s.n + s.n + i) * 2 ^ (s.e + s.e + j) =
      (b ^ s.n * 2 ^ s.e) * (b ^ s.n * 2 ^ s.e) * (b ^ i * 2 ^ j) := by
    simp only [Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  unfold valid advance
  rw [ystep]
  simp only [Nat.pow_add]
  exact bounds

private theorem prefixes_valid {f a b : Nat} (hf : 0 < f) (hb : 0 < b) :
    ∀ k n e, valid f a b (prefixes f a b k n e) := by
  intro k
  induction k with
  | zero =>
    intro n e
    simp [prefixes, valid]
  | succ k ih =>
    intro n e
    exact advance_valid hf hb _ _ _ (ih (n / 2) (e / 2))

private theorem conclude {f a b n e ep k : Nat} (hf : 0 < f) (hb : 0 < b)
    (hsucc : e + 1 = ep) (hn : (prefixes f a b k n e).n = n) (he : (prefixes f a b k n e).e = e)
    (hl : f < (prefixes f a b k n e).lo) (hu : (prefixes f a b k n e).hi < 2*f) :
    b ^ n * 2 ^ e < a ^ n ∧ a ^ n < b ^ n * 2 ^ ep := by
  rw [← hsucc]
  have h := prefixes_valid (a := a) hf hb k n e
  unfold valid at h
  rw [hn, he] at h
  have hy : 0 < b ^ n * 2 ^ e := Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos (by decide))
  have l := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hl hy) h.1
  have u := Nat.lt_of_le_of_lt h.2 (Nat.mul_lt_mul_of_pos_right hu hy)
  constructor
  · exact Nat.lt_of_mul_lt_mul_left l
  · apply Nat.lt_of_mul_lt_mul_left (a := f)
    calc
      f * a ^ n < (2 * f) * (b ^ n * 2 ^ e) := u
      _ = f * (b ^ n * 2 ^ (e+1)) := by rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Strict natural-number bounds certifying the logarithm cell for 41/32. -/
theorem pow_cell_41 :
    32 ^ 1000000000000000000000000000000 * 2 ^ 357552004618083693165971307522 < 41 ^ 1000000000000000000000000000000 ∧
    41 ^ 1000000000000000000000000000000 < 32 ^ 1000000000000000000000000000000 * 2 ^ 357552004618083693165971307523 := by
  exact conclude (f := 2^192) (k := 100) (a := 41) (b := 32)
    (n := 1000000000000000000000000000000) (e := 357552004618083693165971307522) (ep := 357552004618083693165971307523)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Strict natural-number bounds certifying the logarithm cell for 5/4. -/
theorem pow_cell_5 :
    4 ^ 1000000000000000000000000000000 * 2 ^ 321928094887362347870319429489 < 5 ^ 1000000000000000000000000000000 ∧
    5 ^ 1000000000000000000000000000000 < 4 ^ 1000000000000000000000000000000 * 2 ^ 321928094887362347870319429490 := by
  exact conclude (f := 2^192) (k := 100) (a := 5) (b := 4)
    (n := 1000000000000000000000000000000) (e := 321928094887362347870319429489) (ep := 321928094887362347870319429490)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Strict natural-number bounds certifying the logarithm cell for 100006/100000. -/
theorem pow_cell_cap :
    100000 ^ 1000000000000000000000000000000 * 2 ^ 86559105706133573143891833 < 100006 ^ 1000000000000000000000000000000 ∧
    100006 ^ 1000000000000000000000000000000 < 100000 ^ 1000000000000000000000000000000 * 2 ^ 86559105706133573143891834 := by
  exact conclude (f := 2^192) (k := 100) (a := 100006) (b := 100000)
    (n := 1000000000000000000000000000000) (e := 86559105706133573143891833) (ep := 86559105706133573143891834)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms pow_cell_41
#print axioms pow_cell_5
#print axioms pow_cell_cap

end Erdos1052.Prime41LogEnclosures
