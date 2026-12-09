import SeedComposite
import SeedParities
import FourFactors
import Mathlib.Data.Nat.Squarefree

/-! Four distinct ordinary prime factors of the level-18 cofactor. -/

namespace FourOrdinarySeeds

open SeedResidues (triple)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (single_dvd mem_pf odd_dvd)

set_option exponentiation.threshold 800000

theorem at_level {e m : Nat} (level : e % (2*m) = m) : 53^m + 1 ∣ 53^e + 1 := by
  have he : e = m * (2*(e/(2*m))+1) := by
    have div := Nat.div_add_mod e (2*m)
    rw [level] at div
    calc e = 2*m*(e/(2*m))+m := div.symm
         _ = _ := by ring
  have odd : Odd (2*(e/(2*m))+1) := ⟨e/(2*m), rfl⟩
  have power := Odd.nat_add_dvd_pow_add_pow (53^m) 1 odd
  rwa [one_pow, ← pow_mul, ← he] at power

private theorem squarefree_factor {n u : Nat}
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (whole : u ∣ 2*n) (u2 : ¬ 2 ∣ u) (u53 : ¬ 53 ∣ u) : Squarefree u := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pp sq
  have pd : p ∣ u := (Nat.dvd_mul_right p p).trans sq
  have p2 : p ≠ 2 := fun eqn => u2 (eqn ▸ pd)
  have p53 : p ≠ 53 := fun eqn => u53 (eqn ▸ pd)
  have sqn : p^2 ∣ 2*n := by simpa only [pow_two] using sq.trans whole
  have inN := odd_dvd (((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2) sqn
  exact p53 ((unique p).mp ⟨pp, p2, inN⟩)

private theorem vertex {u p : Nat} (mem : p ∈ u.primeFactorsList)
    (u2 : ¬ 2 ∣ u) (u53 : ¬ 53 ∣ u) (part : u ∣ 53^786432+1) :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ∣ 53^786432+1 := by
  have d := Nat.dvd_of_mem_primeFactorsList mem
  exact ⟨Nat.prime_of_mem_primeFactorsList mem, fun e => u2 (e ▸ d),
    fun e => u53 (e ▸ d), d.trans part⟩

/-- Four distinct odd prime factors of the 53 component at a triple level. -/
theorem four {n : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2*786432) = 786432) :
    ∃ seeds : List Nat, seeds.Nodup ∧ seeds.length = 4 ∧ ∀ p ∈ seeds,
      p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ∣ 53^786432+1 := by
  have n53 : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have single := single_dvd h (mem_pf h.2.ne' (by norm_num : Nat.Prime 53) n53)
  rw [Nat.add_comm 1] at single
  have full : 53^786432+1 ∣ 2*n := (at_level level).trans single
  have sub : SeedResidues.pure ∣ 53^786432+1 := SeedCofactorRoots.pure_dvd.trans
    (at_level (by decide : 786432 % (2*262144) = 262144))
  have tr := SeedCofactorRoots.triple_dvd
  obtain ⟨p2, p53⟩ := SeedParities.pure_ordinary
  obtain ⟨t2, t53⟩ := SeedParities.triple_ordinary
  have sf := squarefree_factor unique (sub.trans full) p2 p53
  have st := squarefree_factor unique (tr.trans full) t2 t53
  have low : n.factorization 53 % (2*262144) = 262144 := by omega
  have np := SeedComposite.pure_not_prime h unique low
  have nt := SeedComposite.triple_not_prime h unique level
  obtain ⟨a, ha, b, hb, c, hc, d, hd, ab, ac, ad, bc, bd, cd⟩ :=
    FourFactors.four_factors SeedResidues.pure.primeFactorsList triple.primeFactorsList
      sf.nodup_primeFactorsList st.nodup_primeFactorsList
      (Nat.prod_primeFactorsList sf.ne_zero) (Nat.prod_primeFactorsList st.ne_zero)
      (fun _ hp e => np (e ▸ Nat.prime_of_mem_primeFactorsList hp))
      (fun _ hp e => nt (e ▸ Nat.prime_of_mem_primeFactorsList hp))
  refine ⟨[a,b,c,d], by simp [ab, ac, ad, bc, bd, cd], rfl, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact vertex ha p2 p53 sub
  · exact vertex hb p2 p53 sub
  · exact vertex hc t2 t53 tr
  · exact vertex hd t2 t53 tr

end FourOrdinarySeeds
