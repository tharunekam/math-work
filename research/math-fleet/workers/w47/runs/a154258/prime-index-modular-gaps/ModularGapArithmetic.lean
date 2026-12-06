import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace A154258.ModularGap.Arithmetic

open Nat

/-- The parameter is k−3, avoiding truncated subtractions in the endpoints. -/
def lower (n : ℕ) : ℕ := fib (2 * n + 5) + fib (n + 1) ^ 2

def upper (n : ℕ) : ℕ := fib (2 * n + 5) + fib (n + 2) ^ 2

theorem common_lower (n : ℕ) :
    fib (2 * n + 3) + fib (n + 3) ^ 2 = lower n := by
  have h1 := Nat.fib_two_mul_add_one (n + 1)
  have h2 := Nat.fib_two_mul_add_one (n + 2)
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at h1
  rw [show 2 * (n + 2) + 1 = 2 * n + 5 by omega] at h2
  change fib (2*n+3) = fib (n+2)^2 + fib (n+1)^2 at h1
  change fib (2*n+5) = fib (n+3)^2 + fib (n+2)^2 at h2
  unfold lower
  rw [h1, h2]
  ac_rfl

theorem exact_width (n : ℕ) : upper n = lower n + fib n * fib (n + 3) := by
  have h2 : fib (n + 2) = fib n + fib (n + 1) := Nat.fib_add_two
  have h3 : fib (n + 3) = fib (n + 1) + fib (n + 2) := Nat.fib_add_two
  unfold upper lower
  rw [h3, h2]
  ring

theorem positive_width {n : ℕ} (hn : 0 < n) : lower n < upper n := by
  rw [exact_width]
  have hc : 0 < fib (n + 3) := Nat.fib_pos.mpr (by omega)
  have hf := Nat.mul_pos (Nat.fib_pos.mpr hn) hc
  omega

/-- Strong divisibility gives the prime factor of every zero index. -/
theorem prime_index_dvd_of_common_zero {q l d : ℕ}
    (hq : q.Prime) (hl : l.Prime) (hql : q ∣ fib l) (hqd : q ∣ fib d) : l ∣ d := by
  have hg : q ∣ fib (Nat.gcd l d) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hql hqd
  rcases hl.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left l d) with h | h
  · rw [h, Nat.fib_one] at hg
    exact False.elim (hq.ne_one (Nat.dvd_one.mp hg))
  · simpa only [h] using Nat.gcd_dvd_right l d

theorem double_prime_index_dvd_of_common_zero {q l d : ℕ}
    (hq : q.Prime) (hl : l.Prime) (hql : q ∣ fib (2*l)) (hqd : q ∣ fib d) : l ∣ d := by
  by_cases hd : l ∣ d
  · exact hd
  · let g := Nat.gcd (2*l) d
    have hg : q ∣ fib g := by
      dsimp [g]
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hql hqd
    have hc : Nat.Coprime l d := hl.coprime_iff_not_dvd.mpr hd
    have hcg : Nat.Coprime g l := (hc.of_dvd_right (Nat.gcd_dvd_right _ _)).symm
    have hg2 : g ∣ 2 := hcg.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hg2 with h | h
    · rw [h, Nat.fib_one] at hg
      exact False.elim (hq.ne_one (Nat.dvd_one.mp hg))
    · rw [h, Nat.fib_two] at hg
      exact False.elim (hq.ne_one (Nat.dvd_one.mp hg))

theorem cast_fib_succ_succ (R : Type*) [CommRing R] (n : ℕ) :
    (fib (n+2) : R) = (fib n : R) + (fib (n+1) : R) := by
  rw [Nat.fib_add_two, Nat.cast_add]

theorem cassini (R : Type*) [CommRing R] (n : ℕ) :
    (fib (n+1) : R)^2 - (fib n : R) * (fib (n+1) : R) - (fib n : R)^2 = (-1:R)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (fib (n+2) : R)^2 - (fib (n+1) : R) * (fib (n+2) : R) -
      (fib (n+1) : R)^2 = (-1:R)^(n+1)
    rw [cast_fib_succ_succ R n, pow_succ (-1:R) n]
    calc
      _ = -((fib (n+1) : R)^2 - (fib n : R) * (fib (n+1) : R) - (fib n : R)^2) := by ring
      _ = _ := by rw [ih]; ring

theorem cassini_along_six (R : Type*) [CommRing R] (a j : ℕ) :
    (fib (a+6*j+1) : R)^2 - (fib (a+6*j) : R)*(fib (a+6*j+1) : R) -
      (fib (a+6*j) : R)^2 = (-1:R)^a := by
  have h6 : (-1:R)^6 = 1 := by ring
  rw [cassini, pow_add, pow_mul, h6, one_pow, mul_one]

/-- The quadratic pins the following coordinate to one of two values. -/
theorem next_eq_or_sum {K : Type*} [Field K] {x y z d : K}
    (hy : y^2 - x*y - x^2 = d) (hz : z^2 - x*z - x^2 = d) : y = z ∨ y + z = x := by
  have h : (y-z)*(y+z-x) = 0 := by
    calc
      _ = (y^2-x*y-x^2) - (z^2-x*z-x^2) := by ring
      _ = 0 := by rw [hy, hz, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem three_next {K : Type*} [Field K] {x y z w d : K}
    (hy : y^2-x*y-x^2 = d) (hz : z^2-x*z-x^2 = d) (hw : w^2-x*w-x^2 = d) :
    y=z ∨ y=w ∨ z=w := by
  rcases next_eq_or_sum hy hz with hyz | hyz
  · exact Or.inl hyz
  rcases next_eq_or_sum hy hw with hyw | hyw
  · exact Or.inr (Or.inl hyw)
  · exact Or.inr (Or.inr (add_left_cancel (hyz.trans hyw.symm)))

theorem cancel_state_shift (R : Type*) [CommRing R] (a b d : ℕ) :
    (fib (a+d):R) = (fib (b+d):R) →
    (fib (a+d+1):R) = (fib (b+d+1):R) →
    (fib a:R) = (fib b:R) ∧ (fib (a+1):R) = (fib (b+1):R) := by
  induction d with
  | zero => intro h0 h1; exact ⟨h0,h1⟩
  | succ d ih =>
    intro h0 h1
    change (fib (a+d+1):R) = (fib (b+d+1):R) at h0
    apply ih
    · have hsum : (fib (a+d):R)+(fib (a+d+1):R) = (fib (b+d):R)+(fib (b+d+1):R) := by
        calc
          _ = (fib (a+d+2):R) := (cast_fib_succ_succ R (a+d)).symm
          _ = (fib (b+d+2):R) := h1
          _ = _ := cast_fib_succ_succ R (b+d)
      rw [h0] at hsum
      exact add_right_cancel hsum
    · exact h0

theorem modulus_dvd_fib_difference {q s e : ℕ}
    (h0 : (fib s : ZMod q) = (fib (s+e) : ZMod q))
    (h1 : (fib (s+1) : ZMod q) = (fib (s+e+1) : ZMod q)) : q ∣ fib e := by
  have z : (fib 0 : ZMod q) = (fib e : ZMod q) :=
    (cancel_state_shift (ZMod q) 0 e s
      (by simpa only [Nat.zero_add, Nat.add_comm e s] using h0)
      (by simpa only [Nat.zero_add, Nat.add_comm e s] using h1)).1
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using z.symm)

theorem distinct_six_states {q l : ℕ}
    (hl : l.Prime) (hsix : 6 < l) (rank : ∀ d, q ∣ fib d → l ∣ d)
    (a i j : ℕ) (hlt : i < j) (hspan : j < i+l) :
    ¬((fib (a+6*i):ZMod q) = (fib (a+6*j):ZMod q) ∧
      (fib (a+6*i+1):ZMod q) = (fib (a+6*j+1):ZMod q)) := by
  intro ⟨h0,h1⟩
  let e := j-i
  have he : i+e=j := by dsimp [e]; omega
  have hepos : 0<e := by dsimp [e]; omega
  have helt : e<l := by dsimp [e]; omega
  have heq : a+6*i+6*e = a+6*j := by omega
  have hd := modulus_dvd_fib_difference (q:=q) (s:=a+6*i) (e:=6*e)
    (by simpa only [heq] using h0) (by simpa only [heq] using h1)
  rcases hl.dvd_mul.mp (rank _ hd) with h | h
  · have := Nat.le_of_dvd (by decide : 0<6) h
    omega
  · have := Nat.le_of_dvd hepos h
    omega

#print axioms common_lower
#print axioms exact_width
#print axioms positive_width
#print axioms prime_index_dvd_of_common_zero
#print axioms double_prime_index_dvd_of_common_zero
#print axioms cassini_along_six
#print axioms three_next
#print axioms distinct_six_states

end A154258.ModularGap.Arithmetic
