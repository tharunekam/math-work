import Init

/-! Split-prime descent for the binary norm in Sun's restricted four squares. -/

namespace A308734SplitFive

def Binary (m : Nat) : Prop := ∃ x y : Nat, m = x ^ 2 + y ^ 2

def Slice (q m : Nat) : Prop := ∃ x y : Nat, m = q + x ^ 2 + y ^ 2

def Represented (n : Nat) : Prop :=
  ∃ a b c d x y : Nat, n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + y ^ 2

private theorem binary_integer {m : Nat} :
    Binary m ↔ ∃ x y : Int, (m : Int) = x ^ 2 + y ^ 2 := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, y, by simp⟩
  · rintro ⟨x, y, h⟩
    refine ⟨x.natAbs, y.natAbs, Int.natCast_inj.mp ?_⟩
    rw [Int.natCast_add, Nat.pow_two, Nat.pow_two, Int.natAbs_mul_self, Int.natAbs_mul_self]
    grind

private theorem residues (x y : Int) (h : (x*x + y*y) % 5 = 0) :
    (x - 2*y) % 5 = 0 ∨ (x + 2*y) % 5 = 0 := by
  rw [Int.add_emod, Int.mul_emod x x, Int.mul_emod y y] at h
  have cases5 (z : Int) : z%5 = 0 ∨ z%5 = 1 ∨ z%5 = 2 ∨ z%5 = 3 ∨ z%5 = 4 := by omega
  rcases cases5 x with h₁ | h₁ | h₁ | h₁ | h₁ <;>
    rcases cases5 y with h₂ | h₂ | h₂ | h₂ | h₂ <;> simp_all <;> omega

private theorem divide_five (x y m : Int) (h : 5 * m = x^2 + y^2)
    (r : (x - 2*y) % 5 = 0) : ∃ u v : Int, m = u^2 + v^2 := by
  let q := (x - 2*y) / 5
  have hx : x = 5*q + 2*y := by dsimp [q]; omega
  refine ⟨2*q + y, q, ?_⟩
  rw [hx] at h
  grind

/-- Multiplication by 5 preserves and reflects natural binary norms. -/
theorem five_mul_binary_iff (m : Nat) : Binary (5*m) ↔ Binary m := by
  rw [binary_integer, binary_integer]
  simp only [Int.natCast_mul, Int.cast_ofNat_Int]
  constructor
  · rintro ⟨x, y, h⟩
    have hz : (x*x + y*y) % 5 = 0 := by
      have hs : x*x + y*y = 5*(m : Int) := by grind
      rw [hs]
      omega
    rcases residues x y hz with r | r
    · exact divide_five x y m h r
    · exact divide_five x (-y) m (by grind) (by omega)
  · rintro ⟨u, v, h⟩
    exact ⟨2*u + v, u - 2*v, by grind⟩

theorem five_pow_binary_iff (r m : Nat) : Binary (5^r * m) ↔ Binary m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (5^r) 5, Nat.mul_assoc, five_mul_binary_iff, ih]

/-- Removing any common 5-power from a ternary total and its fixed offset
preserves the existence of the two free natural roots. -/
theorem five_pow_slice_iff (r q m : Nat) :
    Slice (5^r * q) (5^r * m) ↔ Slice q m := by
  have hp : 0 < 5 ^ r := Nat.pow_pos (by decide)
  constructor
  · rintro ⟨x, y, h⟩
    have hqm : q ≤ m := Nat.le_of_mul_le_mul_left (by omega : 5^r*q ≤ 5^r*m) hp
    have hb : Binary (5^r * (m - q)) := by
      refine ⟨x, y, ?_⟩
      rw [Nat.mul_sub]
      omega
    obtain ⟨u, v, eq⟩ := (five_pow_binary_iff r (m-q)).mp hb
    exact ⟨u, v, by omega⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨u, v, eq⟩ := (five_pow_binary_iff r (x^2 + y^2)).mpr ⟨x, y, rfl⟩
    exact ⟨u, v, by grind⟩

def Ternary (m : Nat) : Prop := ∃ c d : Nat, Slice ((2^c * 5^d)^2) m

def Pure (m : Nat) : Prop := ∃ c : Nat, Slice ((2^c)^2) m

/-- At a multiple of 25 the second restricted exponent either vanishes,
or can be decreased after cancelling 25 in the ternary question. -/
theorem ternary_twentyfive (m : Nat) :
    Ternary (25*m) ↔ Pure (25*m) ∨ Ternary m := by
  constructor
  · rintro ⟨c, d, h⟩
    cases d with
    | zero => exact Or.inl ⟨c, by simpa using h⟩
    | succ d =>
      right
      refine ⟨c, d, (five_pow_slice_iff 2 ((2^c * 5^d)^2) m).mp ?_⟩
      have q : (2^c * 5^(d+1))^2 = 25*(2^c * 5^d)^2 := by rw [Nat.pow_succ]; grind
      rwa [q] at h
  · rintro (⟨c, h⟩ | ⟨c, d, h⟩)
    · exact ⟨c, 0, by simpa using h⟩
    · refine ⟨c, d+1, ?_⟩
      have q : (2^c * 5^(d+1))^2 = 25*(2^c * 5^d)^2 := by rw [Nat.pow_succ]; grind
      rw [q]
      exact (five_pow_slice_iff 2 ((2^c * 5^d)^2) m).mpr h

/-- This stops the exact recursion after any requested number of steps. -/
theorem ternary_twentyfive_pow (k m : Nat) :
    Ternary (25^k*m) ↔ Ternary m ∨ ∃ j, 1 ≤ j ∧ j ≤ k ∧ Pure (25^j*m) := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    constructor
    · exact Or.inl
    · rintro (ht | ⟨j, hj, hk, _⟩)
      · exact ht
      · omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (25^k) 25, Nat.mul_assoc, ternary_twentyfive, ih]
    have eq : 25*(25^k*m) = 25^(k+1)*m := by rw [Nat.pow_succ]; grind
    rw [eq]
    constructor
    · rintro (hp | ht | ⟨j, hj, hk, hp⟩)
      · exact Or.inr ⟨k+1, by omega, by omega, hp⟩
      · exact Or.inl ht
      · exact Or.inr ⟨j, hj, by omega, hp⟩
    · rintro (ht | ⟨j, hj, hk, hp⟩)
      · exact Or.inr (Or.inl ht)
      · by_cases e : j = k + 1
        · exact Or.inl (e ▸ hp)
        · exact Or.inr (Or.inr ⟨j, hj, by omega, hp⟩)

private theorem extract_twentyfive (t : Nat) (ht : 0 < t) :
    ∃ k m, 0 < m ∧ m % 25 ≠ 0 ∧ t = 25^k*m := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hmod : t % 25 = 0
    · obtain ⟨k, m, hm, hunit, eq⟩ := ih (t/25) (by omega) (by omega)
      refine ⟨k+1, m, hm, hunit, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (25^k) 25, Nat.mul_assoc, ← eq]
      omega
    · exact ⟨0, t, ht, hmod, by simp⟩

/-- Exact normal form for the full six-witness predicate. For each possible
first square, factor the positive remainder into 25^k times its core. Only
the core needs the full second smooth-root search. The other k terms have
second root a pure power of two. -/
theorem represented_iff_five_core (n : Nat) :
    Represented n ↔ ∃ a b k m : Nat, 0 < m ∧ m % 25 ≠ 0 ∧
      n = (2^a * 3^b)^2 + 25^k*m ∧
      (Ternary m ∨ ∃ j, 1 ≤ j ∧ j ≤ k ∧ Pure (25^j*m)) := by
  constructor
  · rintro ⟨a, b, c, d, x, y, h⟩
    let t := (2^c * 5^d)^2 + x^2 + y^2
    have ht : 0 < t := by
      have h₂ : 0 < 2^c := Nat.pow_pos (by decide)
      have h₅ : 0 < 5^d := Nat.pow_pos (by decide)
      have hq : 0 < (2^c * 5^d)^2 := Nat.pow_pos (Nat.mul_pos h₂ h₅)
      dsimp [t]; omega
    obtain ⟨k, m, hm, hunit, eq⟩ := extract_twentyfive t ht
    refine ⟨a, b, k, m, hm, hunit, ?_, (ternary_twentyfive_pow k m).mp ?_⟩
    · rw [← eq]; dsimp [t]; omega
    · rw [← eq]; exact ⟨c, d, x, y, rfl⟩
  · rintro ⟨a, b, k, m, _, _, h, hT⟩
    obtain ⟨c, d, x, y, eq⟩ := (ternary_twentyfive_pow k m).mpr hT
    exact ⟨a, b, c, d, x, y, by omega⟩

private theorem square_five_pow (k : Nat) : (5^k)^2 = 5^(2*k) := by
  rw [← Nat.pow_mul, Nat.mul_comm k 2]

/-- Every 5-adic dilation of the quadratic family t² + 5·4^c produces a
Sun number when added to any admissible first square. -/
theorem five_dilation_family (a b c r t : Nat) :
    Represented ((2^a * 3^b)^2 + 5^r * (t^2 + 5 * (2^c)^2)) := by
  let k := r / 2
  have hr : r = 2*k ∨ r = 2*k+1 := by dsimp [k]; omega
  rcases hr with he | ho
  · have hB : Binary (5^r * (t^2 + (2*2^c)^2)) :=
      (five_pow_binary_iff r _).mpr ⟨t, 2*2^c, rfl⟩
    obtain ⟨x, y, h⟩ := hB
    refine ⟨a, b, c, k, x, y, ?_⟩
    have q : (2^c * 5^k)^2 = (2^c)^2 * 5^r := by
      rw [Nat.mul_pow, square_five_pow, ← he]
    rw [q]
    grind
  · have hB : Binary (5^r * t^2) :=
      (five_pow_binary_iff r _).mpr ⟨t, 0, by simp⟩
    obtain ⟨x, y, h⟩ := hB
    refine ⟨a, b, c, k+1, x, y, ?_⟩
    have q : (2^c * 5^(k+1))^2 = (2^c)^2 * (5^r * 5) := by
      rw [Nat.mul_pow, square_five_pow, ← Nat.pow_succ]
      have e : 2*(k+1) = r+1 := by omega
      rw [e]
    rw [q]
    grind

end A308734SplitFive
