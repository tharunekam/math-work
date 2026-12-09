module
prelude
public import Unitary53Ordinary
public import Extended53PrimeByDivisors
public import CertifiedBinaryPairs
public import BinaryPairRoots

/-! The six explicit ordinary divisors excluded from the odd half of the binary exponent. -/

@[expose] public section

namespace BinaryCofactor53

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf odd_dvd single_dvd)

/-- The six binary exclusions follow from the numeric seeds and the unitary square obstruction. -/
theorem explicit_binary_divisors {n m : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hbin : padicValNat 2 n = 2*m) (om : Odd m) :
    ∀ d ∈ ([67,139,193,373,409,499] : List ℕ), ¬d ∣ m := by
  intro d hd
  rintro ⟨u, hm⟩
  let q := 4*d+1
  obtain ⟨_, primeCert, q53, nine, _⟩ := BinaryCofactorCertificates.certified_pairs d hd
  obtain ⟨q2, root⟩ := BinaryCofactorCertificates.binary_roots d hd
  have prime : q.Prime := Extended53RoutePrimeDomain.by_divisors_iff.mp primeCert
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← hm])).2
  have mpos : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have factor : n.factorization 2 = (2*d)*u := by
    rw [Nat.factorization_def n Nat.prime_two, hbin, hm, Nat.mul_assoc]
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hu.2.ne').mpr (by
    rw [Nat.factorization_def n Nat.prime_two, hbin]
    omega)
  have component := single_dvd hu (mem_pf hu.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at component
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← factor] at lift
  have qn : q ∣ n := odd_dvd ((Nat.coprime_primes prime Nat.prime_two).mpr q2)
    ((root.trans lift).trans component)
  let vertices : List ℕ := [q, 3]
  have ordinary : ∀ p ∈ vertices, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
    intro p hp
    simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨prime, q2, q53⟩
    · exact ⟨by decide, by decide, by decide⟩
  exact UnitaryOrdinaryPaths.square hu (Unitary53OddPaths.simple_vertices uniq ordinary)
    (q := q) (p := q) (r := 3) [] (by simp [vertices]) (by simp [vertices])
    qn (by simp [UnitaryOrdinaryPaths.follows]) nine

end BinaryCofactor53
