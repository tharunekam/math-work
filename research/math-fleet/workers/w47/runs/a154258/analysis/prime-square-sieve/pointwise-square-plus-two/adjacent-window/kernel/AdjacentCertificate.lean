import SquareCertificate

namespace SunA154258.SquareCertificate

/-- The original A154258 witness at m²+2, with its prime strictly between the two adjacent squares. -/
def AdjacentRepresented (m : ℕ) : Prop :=
  ∃ p i j : ℕ, p.Prime ∧ Odd p ∧ 1 < i ∧ 1 < j ∧
    (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ p + Nat.fib i + Nat.fib j ^ 2 = m ^ 2 + 2 ∧
    (m - 1) ^ 2 < p ∧ p < m ^ 2

protected theorem AdjacentRepresented.represented {m : ℕ} (h : AdjacentRepresented m) : Represented m := by
  obtain ⟨p, i, j, hp, odd, hi, hj, parity, eq, _, _⟩ := h
  exact ⟨p, i, j, hp, odd, hi, hj, parity, eq⟩

private def Row.adjacentCheck (known : List ℕ) (m : ℕ) (r : Row) : Bool :=
  r.check known m && match r with
    | .composite _ => true
    | .witness p _ _ => decide ((m - 1) ^ 2 < p ∧ p < m ^ 2)

private theorem Row.adjacentSound {known : List ℕ} (prime : known.Forall Nat.Prime)
    (m : ℕ) (r : Row) (h : r.adjacentCheck known m = true) (hm : m.Prime) : AdjacentRepresented m := by
  cases r with
  | composite d =>
    simp only [Row.adjacentCheck, Row.check, Bool.and_true, decide_eq_true_eq] at h
    obtain ⟨lo, hi, div⟩ := h
    rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero div) with eq | eq <;> omega
  | witness p i j =>
    simp only [Row.adjacentCheck, Row.check, Bool.and_eq_true_iff, decide_eq_true_eq, Nat.fastFib_eq] at h
    obtain ⟨⟨member, odd, iok, jok, eligible, eq⟩, lo, hi⟩ := h
    exact ⟨p, i, j, List.forall_iff_forall_mem.mp prime p member, Nat.odd_iff.mpr odd, iok, jok,
      eligible.imp Nat.odd_iff.mpr Nat.odd_iff.mpr, eq, lo, hi⟩

def adjacentBlockCheck (known : List ℕ) (m : ℕ) : List Row → Bool
  | [] => true
  | r :: rs => r.adjacentCheck known m && adjacentBlockCheck known (m + 1) rs

theorem adjacentBlock_sound (known : List ℕ) (prime : known.Forall Nat.Prime) (lo : ℕ) (rows : List Row)
    (checked : adjacentBlockCheck known lo rows = true) :
    ∀ m : ℕ, lo ≤ m → m < lo + rows.length → m.Prime → AdjacentRepresented m := by
  induction rows generalizing lo with
  | nil =>
    intro m low high _
    simp only [List.length_nil, Nat.add_zero] at high
    omega
  | cons r rs ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
    intro m low high hm
    by_cases h : m = lo
    · subst m
      exact r.adjacentSound prime lo head hm
    · apply ih (lo + 1) tail m (by omega) _ hm
      simp only [List.length_cons] at high
      omega

#print axioms adjacentBlock_sound
end SunA154258.SquareCertificate
