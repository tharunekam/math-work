prelude
import Init.Data.Nat.Lemmas
import Init.Omega

namespace OeisA67599Research

private theorem linear_le_binary_shift (n : Nat) : n+10 ≤ 2^(n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+4=(n+4)+1 by omega, Nat.pow_succ]
    omega

/-- Once the exponent is at least six, its decimal width is absorbed by
all but six copies of any prime base. -/
theorem exponent_width_after_six {q a E : Nat} (hq : 2 ≤ q)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10*a) :
    E ≤ 10*q^(a-6) := by
  by_cases h : a < 10
  · have hp : 1 ≤ q^(a-6) := Nat.one_le_pow _ _ (by omega)
    exact Nat.le_trans (hsmall h) (by omega)
  · have hb : a ≤ 2^(a-6) := by
      have hh := linear_le_binary_shift (a-10)
      simpa only [show a-10+10=a by omega, show a-10+4=a-6 by omega] using hh
    have hp := Nat.pow_le_pow_left hq (a-6)
    have ht : a ≤ q^(a-6) := Nat.le_trans hb hp
    omega

/-- The exact rational contribution bound for even powerful encodings
forces a small terminal exponent as soon as the largest prime is at least 43. -/
theorem terminal_exponent_at_most_five {q a D E : Nat}
    (hq : 43 ≤ q) (hD : D ≤ 10*q)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10*a)
    (hbound : q^a * 402245102011858274169 < 3*10^26*D*E) : a ≤ 5 := by
  by_cases ha : a ≤ 5
  · exact ha
  · have ha6 : 6 ≤ a := by omega
    have he := exponent_width_after_six (by omega : 2 ≤ q) hsmall hwidth
    have hw : D*E ≤ 100*q^(a-5) := by
      have hh := Nat.mul_le_mul hD he
      simpa only [show a-5=(a-6)+1 by omega, Nat.pow_succ,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
    have hconstant : 3*10^28 ≤ 402245102011858274169*q^5 := by
      have hbase : 3*10^28 ≤ 402245102011858274169*43^5 := by decide
      exact Nat.le_trans hbase (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 5))
    have lower := Nat.mul_le_mul_right (q^(a-5)) hconstant
    have upper := Nat.mul_le_mul_left (3*10^26) hw
    have power : q^a = q^5*q^(a-5) := by
      rw [← Nat.pow_add, show 5+(a-5)=a by omega]
    have hc : 3*10^26*100 = 3*10^28 := by decide
    have bad : 3*10^26*D*E ≤ q^a*402245102011858274169 := by
      calc
        3*10^26*D*E ≤ (3*10^26*100)*q^(a-5) := by
          simpa only [Nat.mul_assoc] using upper
        _ = (3*10^28)*q^(a-5) := by rw [hc]
        _ ≤ (402245102011858274169*q^5)*q^(a-5) := lower
        _ = q^a*402245102011858274169 := by
          rw [power]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega

/-- An odd tens digit followed by four is incompatible with a square. -/
theorem square_ne_odd_tens_four {m c q : Nat} (hq : q % 2 = 1) :
    m*m ≠ 100*c+10*q+4 := by
  intro heq
  have hr := congrArg (fun n => n % 4) heq
  change (m*m)%4=(100*c+10*q+4)%4 at hr
  rw [Nat.mul_mod] at hr
  have rhs : (100*c+10*q+4)%4=2 := by omega
  rw [rhs] at hr
  have hm := Nat.mod_lt m (by decide : 0<4)
  have cases : m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 := by omega
  rcases cases with h | h | h | h <;> rw [h] at hr <;> omega

/-- The exact cube-full contribution budget restricts the largest prime
to the previously enumerated range. -/
theorem cube_full_maximum_prime_bound {q D : Nat}
    (hD : D ≤ 10*q) (hbound : 9*q^3 < 1250*D) : q ≤ 37 := by
  by_cases hq : q ≤ 37
  · exact hq
  · have hq38 : 38 ≤ q := by omega
    have hbase : 12500 ≤ 9*38^2 := by decide
    have hpower := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hq38 2)
    have hl := Nat.mul_le_mul_right q (Nat.le_trans hbase hpower)
    have hu := Nat.mul_le_mul_left 1250 hD
    have lower : 12500*q ≤ 9*q^3 := by
      simpa only [show 3=2+1 by decide, Nat.pow_succ, Nat.mul_assoc] using hl
    have upper : 1250*D ≤ 12500*q := by
      simpa only [← Nat.mul_assoc] using hu
    omega

end OeisA67599Research
