prelude
import RichardsInterval
import TranslatedCover

/-! Convert every checked nonsquare divisor into a prime divisor of the same mod-5 class. -/
namespace W388TranslatedPrime

open WheelRichards W388TranslatedCover

def Nonquadratic (n : Nat) : Prop := n%5 = 2 ∨ n%5 = 3

private theorem product {a b : Nat} (h : Nonquadratic (a*b)) :
    Nonquadratic a ∨ Nonquadratic b := by
  have ha : a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
  have hb : b%5=0 ∨ b%5=1 ∨ b%5=2 ∨ b%5=3 ∨ b%5=4 := by omega
  unfold Nonquadratic at h ⊢
  rw [Nat.mul_mod] at h
  rcases ha with h0 | h1 | h2 | h3 | h4 <;>
    rcases hb with k0 | k1 | k2 | k3 | k4 <;> simp_all

theorem prime_divisor (n : Nat) (h : Nonquadratic n) :
    ∃ p : Nat, PrimeFactor p ∧ Nonquadratic p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases split : ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ a*b=n
    · obtain ⟨a,b,ha,hb,eq⟩ := split
      have la : a < n := by
        have t := Nat.mul_lt_mul_of_pos_left (show 1 < b by omega) (show 0 < a by omega)
        simpa [eq] using t
      have lb : b < n := by
        have t := Nat.mul_lt_mul_of_pos_right (show 1 < a by omega) (show 0 < b by omega)
        simpa [eq] using t
      have hh : Nonquadratic (a*b) := by simpa only [eq] using h
      rcases product hh with left | right
      · obtain ⟨p,prime,cls,divisor⟩ := ih a la left
        exact ⟨p,prime,cls,eq ▸ Nat.dvd_trans divisor (Nat.dvd_mul_right a b)⟩
      · obtain ⟨p,prime,cls,divisor⟩ := ih b lb right
        exact ⟨p,prime,cls,eq ▸ Nat.dvd_trans divisor (Nat.dvd_mul_left b a)⟩
    · have two : 2 ≤ n := by rcases h with hh | hh <;> omega
      exact ⟨n, ⟨two,split⟩, h, Nat.dvd_refl n⟩

theorem prime_hit {x n : Nat} (hit : Hit x n) :
    ∃ p : Nat, PrimeFactor p ∧ p ≤ x ∧ Nonquadratic p ∧ p ∣ n := by
  obtain ⟨d,nontrivial,bounded,cls,divisor⟩ := hit
  obtain ⟨p,prime,pc,pd⟩ := prime_divisor d cls
  have le : p ≤ d := Nat.le_of_dvd (by omega) pd
  exact ⟨p,prime,Nat.le_trans le bounded,pc,Nat.dvd_trans pd divisor⟩

#print axioms prime_divisor
#print axioms prime_hit

end W388TranslatedPrime
