import PrimePowerResidual
import PrimeHigh
import SquareOrderAdapter
import MersenneProper

namespace A226014

/-- Every proper odd prime power fails both the binary first-return and the
Mersenne alternatives appearing in the registered A226014 root. -/
theorem registered_proper_prime_power_exclusion (p e : ℕ) [hp : Fact p.Prime]
    (ho : Odd p) (he : 2 ≤ e) :
    ¬ ((∃ x : ℕ, 0 < x ∧ p^e - 1 = sInf {k : ℕ | 0 < k ∧
        (fun t : ℕ => (t + p^e) / 2 ^ (t + p^e).factorization 2)^[k] 1 = 1} * 2^x) ∨
       (∃ x : ℕ, 0 < x ∧ p^e+1 = 2^x)) := by
  have hp2 := hp.out.two_le
  have hp3 : 3 ≤ p := by obtain ⟨a,ha⟩ := ho; omega
  have hN : 2 < p^e := by
    have h : p ≤ p^e := by simpa using (Nat.pow_le_pow_right hp.out.pos (by omega : 1 ≤ e))
    omega
  rintro (⟨x,hx,heq⟩ | ⟨x,_,hers⟩)
  · let S : Set ℕ := {k | 0 < k ∧ (oddStep (p^e))^[k] 1 = 1}
    change p^e-1 = sInf S * 2^x at heq
    have hne : S.Nonempty := by
      by_contra no
      have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp no
      rw [hempty,Nat.sInf_empty,Nat.zero_mul] at heq
      omega
    have hmem : 0 < sInf S ∧ (oddStep (p^e))^[sInf S] 1 = 1 := Nat.sInf_mem hne
    have hmin (k : ℕ) (hk : 0 < k) (hlt : k < sInf S) :
        (oddStep (p^e))^[k] 1 ≠ 1 := by
      intro hret
      have hmember : k ∈ S := ⟨hk,hret⟩
      exact (Nat.not_lt_of_ge (Nat.sInf_le hmember)) hlt
    have hratio : p^e-1 = 2^x*sInf S := heq.trans (Nat.mul_comm _ _)
    have hs := (prime_two_order_data p ho).2.2
    by_cases high : 2*padicValNat p (2^(orderOf (2 : ZMod p))-1) ≤ e
    · exact prime_high_impossible p e (sInf S) x ho hs high hmem.1 hx hmem.2 hmin hratio
    · have hnc := least_cycle_lt_order (p^e) (sInf S) hN ho.pow hmem.1 hmem.2 hmin
      obtain ⟨he2,hc,hs2⟩ := residual_square_of_cycle p e x (sInf S) ho he
        (by omega) hnc hratio
      exact W9061581.square_ratio_impossible p (sInf S) x hp3 ho hs2 hc (by simpa only [he2] using hratio)
  · exact not_mersenne_odd_proper_power p e x hp.out.one_lt ho he hers

/-- The registered implication, with its original expression and decimal-period
hypothesis, on every natural number supported on one prime. -/
theorem registered_on_prime_powers :
    ∀ n : ℕ, (∃ p e : ℕ, p.Prime ∧ n = p^e) →
      1 < n → Odd n → orderOf (10 : ZMod n) ∣ n-1 →
      ((∃ x : ℕ, 0 < x ∧ n-1 = sInf {k : ℕ | 0 < k ∧
        (fun t : ℕ => (t+n)/2^(t+n).factorization 2)^[k] 1 = 1} * 2^x) ∨
       (∃ x : ℕ, 0 < x ∧ n+1 = 2^x)) → n.Prime := by
  rintro n ⟨p,e,hp,rfl⟩ hn ho _hdecimal hclause
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hz : e=0
  · simp [hz] at hn
  by_cases hu : e=1
  · simpa [hu] using hp
  have hd : p ∣ p^e := dvd_pow_self p hz
  have hop : Odd p := by
    obtain ⟨j,hj⟩ := ho
    have hmod : p % 2 = 1 := by
      by_contra h
      have bad := dvd_trans (by omega : 2 ∣ p) hd
      omega
    exact ⟨p/2, by omega⟩
  exact False.elim (registered_proper_prime_power_exclusion p e hop (by omega) hclause)

end A226014

#print axioms A226014.registered_proper_prime_power_exclusion
#print axioms A226014.registered_on_prime_powers
