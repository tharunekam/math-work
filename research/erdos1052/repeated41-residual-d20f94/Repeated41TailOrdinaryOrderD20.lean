import Repeated41TailRootOrderD20
import Repeated41Tail1913Structure

namespace Repeated41TailOrdinaryOrderD20

open Repeated41Tail1913Structure Repeated41TailRootOrderD20

/-- The prime 5 already supplies 3, and 13 already supplies 7. -/
theorem excludes_anchor_successors {u p : ℕ} {ordinary : ℕ → Prop} (L : Laws u ordinary)
    (hlarge : 15 < p) (ho : ordinary p) : ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 := by
  constructor
  · intro h
    have := L.unique 3 (Or.inl rfl) p 5 ho L.five h (by decide)
    omega
  · intro h
    have := L.unique 7 (Or.inr rfl) p 13 ho L.thirteen h (by decide)
    omega

/-- Every ordinary prime root above 15 lies in the progression 1 modulo 12d. -/
theorem twelve_mul_dvd_prime_sub_one {u : ℕ} {ordinary : ℕ → Prop} (L : Laws u ordinary)
    (d p : ℕ) (hd : d = 2657 ∨ d = 2659) (hp : p.Prime) (hlarge : 15 < p)
    (ho : ordinary p) (hdiv : p ∣ 4 ^ d + 1) : 12 * d ∣ p - 1 := by
  have hroot := four_mul_dvd_prime_sub_one d p hd hp hlarge hdiv
  have hsucc := (excludes_anchor_successors L hlarge ho).1
  have hn : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hthree : 3 ∣ p - 1 := by omega
  have cop : Nat.Coprime 3 (4 * d) := by rcases hd with rfl | rfl <;> decide
  rw [show 12 * d = 3 * (4 * d) by omega]
  exact cop.mul_dvd_of_dvd_of_dvd hthree hroot

#print axioms excludes_anchor_successors
#print axioms twelve_mul_dvd_prime_sub_one

end Repeated41TailOrdinaryOrderD20
