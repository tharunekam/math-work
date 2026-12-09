import Mathlib

namespace OMA.EricksonBoundary

/-- Extract the common modulus by dividing g by four distinct prime factors.
All other prime factors of g survive this division. -/
theorem product_factor {g a b c d : Nat}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (aG : a ∣ g) (bG : b ∣ g) (cG : c ∣ g) (dG : d ∣ g) :
    a*b*c*d ∣ g := by
  have a_b := (Nat.coprime_primes ha hb).mpr ab.ne
  have a_c := (Nat.coprime_primes ha hc).mpr (lt_trans ab bc).ne
  have a_d := (Nat.coprime_primes ha hd).mpr (lt_trans ab (lt_trans bc cd)).ne
  have b_c := (Nat.coprime_primes hb hc).mpr bc.ne
  have b_d := (Nat.coprime_primes hb hd).mpr (lt_trans bc cd).ne
  have c_d := (Nat.coprime_primes hc hd).mpr cd.ne
  have abG := a_b.mul_dvd_of_dvd_of_dvd aG bG
  have abcG := (Nat.coprime_mul_iff_left.mpr ⟨a_c,b_c⟩).mul_dvd_of_dvd_of_dvd abG cG
  exact (Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨a_d,b_d⟩,c_d⟩).mul_dvd_of_dvd_of_dvd abcG dG

theorem prime_survives {g a b c d z q : Nat} (hq : q.Prime)
    (hg : g=(a*b*c*d)*z) (h : q ∣ g)
    (na : ¬q ∣ a) (nb : ¬q ∣ b) (nc : ¬q ∣ c) (nd : ¬q ∣ d) : q ∣ 2*z := by
  rw [hg] at h
  have hz : q ∣ z := by
    rcases hq.dvd_mul.mp h with prod | exact_z
    · rcases hq.dvd_mul.mp prod with abc | d_only
      · rcases hq.dvd_mul.mp abc with ab | c_only
        · exact (hq.dvd_mul.mp ab).elim (fun t => (na t).elim) (fun t => (nb t).elim)
        · exact (nc c_only).elim
      · exact (nd d_only).elim
    · exact exact_z
  exact dvd_mul_of_dvd_right hz 2

theorem quotient_cut {g p P z : Nat} (bound : 48*p^2 ≤ P) (hz : 0 < z)
    (split : g=P*z) : 4*p^2*(5*(2*z)+1) ≤ g := by
  have h1 := Nat.mul_le_mul_right z bound
  have h2 := Nat.mul_le_mul_left (p^2) (show 1 ≤ z by omega)
  nlinarith only [h1,h2,split,Nat.zero_le (p^2*z)]

#print axioms product_factor
#print axioms prime_survives
#print axioms quotient_cut
end OMA.EricksonBoundary
