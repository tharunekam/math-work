prelude
import Init.Data.Nat.Dvd
import Init.Omega
import Init.Data.AC
import Init.Data.Int.Pow
import Init.RCases
import Init.TacticsExtra
import Init.ByCases

/-! The squarefree part of Ian Richards' 4j-1 construction. A factor is
prime exactly when it is at least two and has no decomposition into two
factors at least two. This file uses only the language of natural numbers. -/

namespace WheelRichards

def PrimeFactor (p : Nat) : Prop :=
  2 ≤ p ∧ ¬ ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ a * b = p

private theorem factor_three {a b : Nat} (h : (a*b) % 4 = 3) :
    a % 4 = 3 ∨ b % 4 = 3 := by
  have ha : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 := by omega
  have hb : b%4 = 0 ∨ b%4 = 1 ∨ b%4 = 2 ∨ b%4 = 3 := by omega
  rw [Nat.mul_mod] at h
  rcases ha with h0 | h1 | h2 | h3 <;> rcases hb with k0 | k1 | k2 | k3 <;> simp_all

theorem prime_three_divisor (n : Nat) (h : n%4 = 3) :
    ∃ p : Nat, PrimeFactor p ∧ p%4=3 ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hf : ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ a*b=n
    · obtain ⟨a,b,ha,hb,eq⟩ := hf
      have la : a < n := by
        have t := Nat.mul_lt_mul_of_pos_left (show 1 < b by omega) (show 0 < a by omega)
        simpa [eq] using t
      have lb : b < n := by
        have t := Nat.mul_lt_mul_of_pos_right (show 1 < a by omega) (show 0 < b by omega)
        simpa [eq] using t
      have hh : (a*b)%4=3 := by simpa only [eq] using h
      rcases factor_three hh with ah | bh
      · obtain ⟨p,hp,pr,pd⟩ := ih a la ah
        exact ⟨p,hp,pr,eq ▸ Nat.dvd_trans pd (Nat.dvd_mul_right a b)⟩
      · obtain ⟨p,hp,pr,pd⟩ := ih b lb bh
        exact ⟨p,hp,pr,eq ▸ Nat.dvd_trans pd (Nat.dvd_mul_left b a)⟩
    · exact ⟨n, ⟨by omega, hf⟩, h, Nat.dvd_refl _⟩

/-- If p divides 4j-1 and is 3 modulo 4, j is in one predetermined p-row. -/
theorem row_of_factor (p j t : Nat) (hp : p%4=3) (eq : 4*j=1+p*t) :
    j%p=((p+1)/4)%p := by
  have hmod : (p*t)%4=3 := by omega
  rw [Nat.mul_mod, hp] at hmod
  have ht : t%4=1 := by
    have all : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
    rcases all with z | z | z | z <;> simp_all
  have teq : t = 4*(t/4) + 1 := by omega
  have calcj : 4*j = (p+1) + 4*(p*(t/4)) := by
    calc 4*j = 1+p*t := eq
         _ = 1 + p*(4*(t/4)+1) := by rw [← teq]
         _ = _ := by simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
  have jeq : j=(p+1)/4+p*(t/4) := by omega
  rw [jeq, Nat.add_mul_mod_self_left]

/-- With cutoff 4N, one residue per prime 3 modulo 4 covers 1,...,N. -/
theorem richards_interval (N j : Nat) (one : 1 ≤ j) (last : j ≤ N) :
    ∃ p : Nat, PrimeFactor p ∧ p%4=3 ∧ p ≤ 4*N ∧ j%p=((p+1)/4)%p := by
  obtain ⟨p, prime, cls, dvd⟩ := prime_three_divisor (4*j-1) (by omega)
  have le := Nat.le_of_dvd (show 0 < 4*j-1 by omega) dvd
  obtain ⟨t, eq⟩ := dvd
  exact ⟨p, prime, cls, by omega, row_of_factor p j t cls (by omega)⟩

#print axioms prime_three_divisor
#print axioms row_of_factor
#print axioms richards_interval

end WheelRichards
