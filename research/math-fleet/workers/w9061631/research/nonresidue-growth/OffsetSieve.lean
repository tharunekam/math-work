import Mathlib

namespace Sierpinski.OffsetSieve

def Witness (p : ℕ) : Prop :=
  ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ, a ∣ x ∧ b ∣ x ∧
    ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

/-- The local implication underlying the arbitrary-power logarithmic sieve. -/
theorem of_offset_prime_divisor {p m q : ℕ}
    (h5 : 5 ∣ p+m) (hm : 0<m) (hcap : m ≤ 2*p)
    (hc : q.Coprime 5) (hq : q ∣ p+m) (hminus : m ∣ q+1) :
    Witness p := by
  obtain ⟨x,hx⟩ := h5
  have hqx : q ∣ x := hc.dvd_of_dvd_mul_left (hx ▸ hq)
  have hoff : 5*x-p=m := by omega
  exact ⟨x,by omega,by omega,q,1,hqx,one_dvd _,Or.inl (by simpa only [hoff] using hminus)⟩

theorem avoids_local_class {p m q : ℕ} (hne : ¬ Witness p)
    (hp : p%5=1) (hr : m%5=4) (hm : 0<m) (hcap : m ≤ 2*p)
    (hc : q.Coprime 5) (hminus : m ∣ q+1) : ¬ q ∣ p+m := by
  intro hd
  apply hne
  apply of_offset_prime_divisor (m := m) (q := q) _ hm hcap hc hd hminus
  exact Nat.dvd_of_mod_eq_zero (by omega)

end Sierpinski.OffsetSieve
