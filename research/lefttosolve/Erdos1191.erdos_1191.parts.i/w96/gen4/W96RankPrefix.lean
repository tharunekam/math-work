import FormalConjecturesUtil

/-! Transfer a uniform dyadic rank cap across a finite truncation and an affine
upper bound. All coefficients and shifts are permitted to depend on the finite
prefix. -/

namespace W96RankPrefix

/-- The new sequence starts with `p` prefix marks and then follows a tail
controlled by the old sequence after `q` discarded marks. -/
theorem transfer_dyadic_caps {a b : ℕ → ℕ} (ha : Monotone a) (hb : Monotone b)
    {D L C p q : ℕ}
    (cap : ∀ k : ℕ, a (2 ^ k) ≤ D * (k + 1) * (2 ^ k) ^ 2)
    (tail : ∀ n : ℕ, b (p + n) ≤ L * a (q + n) + C) :
    ∃ D' : ℕ, ∀ k : ℕ, b (2 ^ k) ≤ D' * (k + 1) * (2 ^ k) ^ 2 := by
  refine ⟨L * D * (q + 1) * (2 ^ q) ^ 2 + C, fun k => ?_⟩
  have one : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (by positivity)
  have qmul : q ≤ q * 2 ^ k := by
    simpa using Nat.mul_le_mul_left q one
  have shift : q + 2 ^ k ≤ 2 ^ (k + q) := by
    calc
      q + 2 ^ k ≤ (q + 1) * 2 ^ k := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ 2 ^ q * 2 ^ k := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self : q + 1 ≤ 2 ^ q)
      _ = 2 ^ (k + q) := by rw [pow_add, Nat.mul_comm (2 ^ k)]
  have indexBound : k + q + 1 ≤ (k + 1) * (q + 1) := by nlinarith
  have unitBound : 1 ≤ (k + 1) * (2 ^ k) ^ 2 := Nat.succ_le_of_lt (by positivity)
  have absorb : C ≤ C * ((k + 1) * (2 ^ k) ^ 2) := by
    simpa using Nat.mul_le_mul_left C unitBound
  calc
    b (2 ^ k) ≤ b (p + 2 ^ k) := hb (by omega)
    _ ≤ L * a (q + 2 ^ k) + C := tail _
    _ ≤ L * (D * (k + q + 1) * (2 ^ (k + q)) ^ 2) + C := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ((ha shift).trans (cap _))) _
    _ ≤ L * (D * ((k + 1) * (q + 1)) * (2 ^ k * 2 ^ q) ^ 2) +
          C * ((k + 1) * (2 ^ k) ^ 2) := by
      rw [pow_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left D indexBound))) absorb
    _ = _ := by ring

/-- The increasing enumeration of a superset is coordinatewise bounded by any
increasing sequence whose range it contains. -/
theorem le_of_range_subset {b g : ℕ → ℕ} (hb : StrictMono b) (hg : StrictMono g)
    (sub : Set.range g ⊆ Set.range b) : ∀ n, b n ≤ g n := by
  classical
  have ex (n : ℕ) : ∃ j, b j = g n := sub ⟨n, rfl⟩
  choose t ht using ex
  have mono : StrictMono t := by
    intro i j hij
    by_contra! hji
    have le := hb.monotone hji
    rw [ht i, ht j] at le
    exact (not_le_of_gt (hg hij)) le
  have lower (n : ℕ) : n ≤ t n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (mono (Nat.lt_succ_self n))
  intro n
  exact (hb.monotone (lower n)).trans_eq (ht n)

/-- Embedding an admissible tail into the range of a new increasing sequence
preserves the existence of a uniform dyadic rank coefficient. -/
theorem transfer_of_range_subset {a b g : ℕ → ℕ} (ha : Monotone a)
    (hb : StrictMono b) (hg : StrictMono g) (sub : Set.range g ⊆ Set.range b)
    {D L C q : ℕ}
    (cap : ∀ k : ℕ, a (2 ^ k) ≤ D * (k + 1) * (2 ^ k) ^ 2)
    (bound : ∀ n : ℕ, g n ≤ L * a (q + n) + C) :
    ∃ D' : ℕ, ∀ k : ℕ, b (2 ^ k) ≤ D' * (k + 1) * (2 ^ k) ^ 2 := by
  apply transfer_dyadic_caps (p := 0) ha hb.monotone cap (L := L) (C := C) (q := q)
  intro n
  simpa only [Nat.zero_add] using (le_of_range_subset hb hg sub n).trans (bound n)

end W96RankPrefix
