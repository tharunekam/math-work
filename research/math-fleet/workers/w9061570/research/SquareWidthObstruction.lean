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
forces a small terminal exponent as soon as the largest prime is at least 41. -/
theorem terminal_exponent_at_most_five {q a D E : Nat}
    (hq : 41 ≤ q) (hD : D ≤ 10*q)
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
      have hbase : 3*10^28 ≤ 402245102011858274169*41^5 := by decide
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

private theorem linear_le_shifted_binary (n : Nat) : n+34 ≤ 34*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- The universal positive-gain budget bounds every exponent of a powerful
fixed point by 33, independently of its largest prime. -/
theorem powerful_exponent_at_most_thirty_three {p a : Nat} (hp : 2 ≤ p)
    (hbound : p^a*402245102011858274169 < 100*10^27*p*a) : a ≤ 33 := by
  by_cases ha : a ≤ 33
  · exact ha
  · have ha34 : 34 ≤ a := by omega
    have hlinear : a ≤ 34*2^(a-34) := by
      have h := linear_le_shifted_binary (a-34)
      simpa only [show a-34+34=a by omega] using h
    have hbase : 100*10^27*34 ≤ 402245102011858274169*2^33 := by decide
    have hfirst := Nat.mul_le_mul_left (100*10^27) hlinear
    have hsecond := Nat.mul_le_mul_right (2^(a-34)) hbase
    have ht : 100*10^27*a ≤ 402245102011858274169*2^(a-1) := by
      calc
        100*10^27*a ≤ (100*10^27*34)*2^(a-34) := by
          simpa only [Nat.mul_assoc] using hfirst
        _ ≤ (402245102011858274169*2^33)*2^(a-34) := hsecond
        _ = 402245102011858274169*2^(a-1) := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show 33+(a-34)=a-1 by omega]
    have hpower := Nat.mul_le_mul_left 402245102011858274169 (Nat.pow_le_pow_left hp (a-1))
    have hthird := Nat.mul_le_mul_right p (Nat.le_trans ht hpower)
    have hfactor : p^(a-1)*p=p^a := by
      rw [← Nat.pow_succ, show (a-1).succ=a by omega]
    have hthird' : 100*10^27*a*p ≤ 402245102011858274169*(p^(a-1)*p) := by
      simpa only [Nat.mul_assoc] using hthird
    rw [hfactor] at hthird'
    have hreverse : 100*10^27*p*a ≤ p^a*402245102011858274169 := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hthird'
    omega

/-- After the width bound and leading even block are applied, the sharpened
gain budget forces every repeated exponent to be at most 24. -/
theorem even_powerful_exponent_at_most_twenty_four {p a : Nat} (hp : 2 ≤ p)
    (hbound : p^(a-2)*402245102011858274169 < 3*10^27) : a ≤ 24 := by
  by_cases ha : a ≤ 24
  · exact ha
  · have ha25 : 25 ≤ a := by omega
    have ht : 1 ≤ p^(a-25) := Nat.one_le_pow _ _ (by omega)
    have h₁ : 2^23 ≤ p^23 := Nat.pow_le_pow_left hp 23
    have h₂ : p^23 ≤ p^(a-2) := by
      have h := Nat.mul_le_mul_left (p^23) ht
      simpa only [Nat.mul_one, ← Nat.pow_add, show 23+(a-25)=a-2 by omega] using h
    have hconstant : 3*10^27 ≤ 2^23*402245102011858274169 := by decide
    have hscaled := Nat.mul_le_mul_right 402245102011858274169 (Nat.le_trans h₁ h₂)
    have := Nat.le_trans hconstant hscaled
    omega

/-- An odd powerful fixed point also omits the positive contribution of prime
two, leaving the smaller universal exponent bound 14. -/
theorem odd_powerful_exponent_at_most_fourteen {p a : Nat} (hp : 3 ≤ p)
    (hbound : 5*p^(a-2)*402245102011858274169 < 2*10^27) : a ≤ 14 := by
  by_cases ha : a ≤ 14
  · exact ha
  · have ha15 : 15 ≤ a := by omega
    have ht : 1 ≤ p^(a-15) := Nat.one_le_pow _ _ (by omega)
    have h₁ : 3^13 ≤ p^13 := Nat.pow_le_pow_left hp 13
    have h₂ : p^13 ≤ p^(a-2) := by
      have h := Nat.mul_le_mul_left (p^13) ht
      simpa only [Nat.mul_one, ← Nat.pow_add, show 13+(a-15)=a-2 by omega] using h
    have hconstant : 2*10^27 ≤ 5*3^13*402245102011858274169 := by decide
    have hscaled := Nat.mul_le_mul_right 402245102011858274169
      (Nat.mul_le_mul_left 5 (Nat.le_trans h₁ h₂))
    have := Nat.le_trans hconstant hscaled
    omega

end OeisA67599Research
