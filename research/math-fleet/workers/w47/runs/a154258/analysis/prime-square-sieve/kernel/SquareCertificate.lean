import PrattCore
import Mathlib.Data.Nat.Fib.Basic

namespace SunA154258.SquareCertificate
open SunA154258.ConsecutiveShifts.Pratt

/-- The Lucas checks are independent of the proof terms for the prime factors. -/
def lucasCheck (p g f : ℕ) (xs : List ℕ) : Bool :=
  decide (1 < p ∧ p < 2 ^ f) && (xs.prod == p - 1) &&
    (powMod p g f (p - 1) == 1) &&
    xs.all (fun q => powMod p g f ((p - 1) / q) != 1)

private theorem prime_in_product (q : ℕ) (hq : q.Prime) (xs : List ℕ)
    (hx : ∀ x ∈ xs, x.Prime) (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons x xs ih =>
    rcases hq.dvd_mul.mp hd with head | tail
    · rcases (Nat.dvd_prime (hx x (List.mem_cons_self ..))).mp head with one | same
      · exact False.elim (hq.ne_one one)
      · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons_of_mem _ (ih (fun u hu => hx u (List.mem_cons_of_mem _ hu)) tail)

theorem certified (p g f : ℕ) (xs : List ℕ) (hp : xs.Forall Nat.Prime)
    (hc : lucasCheck p g f xs = true) : p.Prime := by
  simp only [lucasCheck, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨lo, hi⟩, factor⟩, one⟩, tests⟩ := hc
  have b : p - 1 < 2 ^ f := by omega
  apply lucas_primality p (g : ZMod p)
  · rw [← powMod_cast p g f _ b, one, Nat.cast_one]
  · intro q prime divisor same
    have mem := prime_in_product q prime xs (List.forall_iff_forall_mem.mp hp) (factor.symm ▸ divisor)
    have different : powMod p g f ((p - 1) / q) ≠ 1 := by
      simpa only [bne_iff_ne] using List.all_eq_true.mp tests q mem
    have cut : (p - 1) / q < 2 ^ f := lt_of_le_of_lt (Nat.div_le_self _ _) b
    have value := (powMod_cast p g f _ cut).trans same
    have reduce := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using value)
    rw [Nat.mod_eq_of_lt (powMod_lt _ _ _ _ (by omega)), Nat.mod_eq_of_lt lo] at reduce
    exact different reduce

def Represented (m : ℕ) : Prop :=
  ∃ p i j : ℕ, p.Prime ∧ Odd p ∧ 1 < i ∧ 1 < j ∧
    (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ p + Nat.fib i + Nat.fib j ^ 2 = m ^ 2 + 2

inductive Row where
  | composite (d : ℕ)
  | witness (p i j : ℕ)

def Row.check (known : List ℕ) (m : ℕ) : Row → Bool
  | .composite d => decide (1 < d ∧ d < m ∧ m % d = 0)
  | .witness p i j => decide (p ∈ known ∧ p % 2 = 1 ∧ 1 < i ∧ 1 < j ∧
      (Nat.fastFib i % 2 = 1 ∨ Nat.fastFib j % 2 = 1) ∧
      p + Nat.fastFib i + Nat.fastFib j ^ 2 = m ^ 2 + 2)

private theorem Row.sound {known : List ℕ} (prime : known.Forall Nat.Prime)
    (m : ℕ) (r : Row) (h : r.check known m = true) (hm : m.Prime) : Represented m := by
  cases r with
  | composite d =>
    simp only [Row.check, decide_eq_true_eq] at h
    obtain ⟨lo, hi, div⟩ := h
    rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero div) with eq | eq <;> omega
  | witness p i j =>
    simp only [Row.check, decide_eq_true_eq, Nat.fastFib_eq] at h
    obtain ⟨member, odd, iok, jok, eligible, eq⟩ := h
    exact ⟨p, i, j, List.forall_iff_forall_mem.mp prime p member, Nat.odd_iff.mpr odd, iok, jok,
      eligible.imp Nat.odd_iff.mpr Nat.odd_iff.mpr, eq⟩

def blockCheck (known : List ℕ) (m : ℕ) : List Row → Bool
  | [] => true
  | r :: rs => r.check known m && blockCheck known (m + 1) rs

theorem block_sound (known : List ℕ) (prime : known.Forall Nat.Prime) (lo : ℕ) (rows : List Row)
    (checked : blockCheck known lo rows = true) :
    ∀ m : ℕ, lo ≤ m → m < lo + rows.length → m.Prime → Represented m := by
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
      exact r.sound prime lo head hm
    · apply ih (lo + 1) tail m (by omega) _ hm
      simp only [List.length_cons] at high
      omega

#print axioms certified
#print axioms block_sound
end SunA154258.SquareCertificate
