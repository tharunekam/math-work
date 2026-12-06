module

public import DecimalIndexCRT
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq

public section
namespace A154258.Decimal

theorem fibPair_eq_nat_fib (n : ℕ) : fibPair n=(Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => simp [fibPair]
  | succ n ih =>
    rw [fibPair,ih]
    change (Nat.fib (n+1),Nat.fib n+Nat.fib (n+1)) =
      (Nat.fib (n+1),Nat.fib (n+2))
    rw [Nat.fib_add_two]

/-- Arbitrary binary and quinary residues are selected independently,
provided that the binary target is odd. -/
theorem fibonacci_independent_residues (a b v w : ℕ) (hv : v%2=1) :
    ∃ n : ℕ, Nat.ModEq (2^a) (Nat.fib n) v ∧ Nat.ModEq (5^b) (Nat.fib n) w := by
  obtain ⟨n,hv',hw'⟩ := binary_quinary_residues a b v w hv
  rw [fibPair_eq_nat_fib] at hv' hw'
  have h2 : Nat.ModEq (4*2^a) (Nat.fib n) v := hv'
  have h5 : Nat.ModEq (5*5^b) (Nat.fib n) w := hw'
  exact ⟨n,h2.of_dvd (dvd_mul_left _ _),h5.of_dvd (dvd_mul_left _ _)⟩

theorem fibonacci_odd_binary_quinary_class (a b z : ℕ) (hz : z%2=1) :
    ∃ n : ℕ, Nat.ModEq (2^a*5^b) (Nat.fib n) z := by
  obtain ⟨n,h2,h5⟩ := fibonacci_independent_residues a b z z hz
  have cp : Nat.Coprime (2^a) (5^b) := ((show Nat.Coprime 2 5 by decide).pow_left a).pow_right b
  exact ⟨n,(Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨h2,h5⟩⟩

/-- Every odd terminal decimal string occurs in the Fibonacci sequence. -/
theorem fibonacci_every_odd_decimal_suffix (digits z : ℕ) (hz : z%2=1) :
    ∃ n : ℕ, Nat.ModEq (10^digits) (Nat.fib n) z := by
  simpa only [←Nat.mul_pow] using fibonacci_odd_binary_quinary_class digits digits z hz

/-- The independent residues recur in every interval of six times the
modulus many consecutive indices. The two targets may differ. -/
theorem fibonacci_independent_residues_in_window (a b v w start : ℕ) (hv : v%2=1) :
    ∃ n, start≤n ∧ n<start+6*(2^a*5^b) ∧
      Nat.ModEq (2^a) (Nat.fib n) v ∧ Nat.ModEq (5^b) (Nat.fib n) w := by
  cases b with
  | zero =>
    obtain ⟨n,lo,up,h⟩ := binary_residue_in_window a v start hv
    rw [fibPair_eq_nat_fib] at h
    have h₂ : Nat.ModEq (4*2^a) (Nat.fib n) v := h
    exact ⟨n,lo,by simpa using up,h₂.of_dvd (dvd_mul_left _ _),by simp [Nat.ModEq,Nat.mod_one]⟩
  | succ k =>
    have power : 5^(k+1)=5*5^k := by rw [Nat.pow_succ,Nat.mul_comm]
    have hb (j e : Nat) (d : 2^e ∣ 4*2^j) (hl : 60*2^j*5^k≤6*(2^e*5^(k+1))) :
        ∃ n, start≤n ∧ n<start+6*(2^e*5^(k+1)) ∧
          Nat.ModEq (2^e) (Nat.fib n) v ∧ Nat.ModEq (5^(k+1)) (Nat.fib n) w := by
      obtain ⟨n,lo,up,h2,h5⟩ := binary_quinary_residues_in_window j k v w start hv
      rw [fibPair_eq_nat_fib] at h2 h5
      have H : Nat.ModEq (4*2^j) (Nat.fib n) v := h2
      have K : Nat.ModEq (5*5^k) (Nat.fib n) w := h5
      exact ⟨n,lo,Nat.lt_of_lt_of_le up (Nat.add_le_add_left hl start),H.of_dvd d,by simpa only [power] using K⟩
    cases a with
    | zero =>
      obtain ⟨n,lo,up,h⟩ := quinary_residue_in_window k w start
      rw [fibPair_eq_nat_fib] at h
      have h5 : Nat.ModEq (5*5^k) (Nat.fib n) w := h
      refine ⟨n,lo,?_,by simp [Nat.ModEq,Nat.mod_one],by simpa only [power] using h5⟩
      rw [power]
      simp only [Nat.pow_zero,Nat.one_mul]
      omega
    | succ i =>
      cases i with
      | zero =>
        apply hb 0 1 (by decide)
        rw [power]
        simp only [Nat.pow_zero,Nat.pow_one,Nat.mul_one]
        omega
      | succ j =>
        have e : 2^(j+2)=4*2^j := by simp only [Nat.pow_succ]; grind
        apply hb j (j+2) (by rw [e])
        rw [power,e]
        have eq : 6*(4*2^j*(5*5^k))=2*(60*2^j*5^k) := by grind
        rw [eq]
        omega

/-- Every odd decimal suffix occurs in every interval of six times
its decimal modulus many consecutive Fibonacci indices. -/
theorem fibonacci_every_odd_decimal_suffix_in_window (digits z start : ℕ) (hz : z%2=1) :
    ∃ n, start≤n ∧ n<start+6*10^digits ∧ Nat.ModEq (10^digits) (Nat.fib n) z := by
  obtain ⟨n,lo,up,h2,h5⟩ := fibonacci_independent_residues_in_window digits digits z z start hz
  have cp : Nat.Coprime (2^digits) (5^digits) :=
    ((show Nat.Coprime 2 5 by decide).pow_left digits).pow_right digits
  have H := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨h2,h5⟩
  exact ⟨n,lo,by simpa only [←Nat.mul_pow] using up,by simpa only [←Nat.mul_pow] using H⟩

end A154258.Decimal

#print axioms A154258.Decimal.fibonacci_independent_residues
#print axioms A154258.Decimal.fibonacci_odd_binary_quinary_class
#print axioms A154258.Decimal.fibonacci_every_odd_decimal_suffix

#print axioms A154258.Decimal.fibonacci_independent_residues_in_window
#print axioms A154258.Decimal.fibonacci_every_odd_decimal_suffix_in_window
