import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

/-!
# Forced cyclotomic divisors in the simultaneous valuation-six case

The registered parent and the unitary divisor lemmas are due to
@ApolloLaboratory. These consequences specialize them at both marked primes.
-/

namespace E1052Simultaneous

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

theorem forced_layer {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hmod : n.factorization p % 128 = 64) :
    p ^ 64 + 1 ∣ 2 * n :=
  (layer (d := 64) hmod).trans (ufac hn hp hpn)

theorem odd_factor_forced {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hmod : n.factorization p % 128 = 64)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqdiv : q ∣ p ^ 64 + 1) : q ∣ n :=
  odd_dvd_of_two_mul hq hq2 (hqdiv.trans (forced_layer hn hp hpn hmod))

end E1052Simultaneous
