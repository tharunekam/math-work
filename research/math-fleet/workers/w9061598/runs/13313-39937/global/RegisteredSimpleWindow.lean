import SimpleWindow
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

/-! Exact H1 simple-prime binding. The unitary-factor lemmas are due to @ApolloLaboratory. -/
open Finset
namespace E1052SimpleWindow
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

/-- The unique six from the simple prime five excludes every further contribution to three. -/
theorem registered_residue {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (floorS : ∀ r ∈ S, 5815 ≤ r)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (hp : p.Prime) (hd : p ∣ n)
    (p3 : p ≠ 3) (p5 : p ≠ 5) : p ^ n.factorization p % 3 = 1 := by
  have prime3 : Nat.Prime 3 := by decide
  have sf3 := simple_of_lt_floor hn hS floorS prime3 (by decide) (by decide) h3
  have sf5 := simple_of_lt_floor hn hS floorS (by decide : Nat.Prime 5) (by decide) (by decide) h5
  have pMem := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
  have nonzero : p ^ n.factorization p % 3 ≠ 0 := by
    intro h
    have pt := prime3.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    exact p3 ((Nat.prime_dvd_prime_iff_eq prime3 hp).mp pt).symm
  have notTwo : p ^ n.factorization p % 3 ≠ 2 := by
    intro h
    have firstDiv : 3 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
    have fiveDiv : 3 ∣ 1 + 5 ^ n.factorization 5 := by rw [sf5.2]; decide
    exact no_two_sources_of_simple_odd hn pMem sf5.1 p5 prime3 (by decide) sf3.2 firstDiv fiveDiv
  omega
#print axioms registered_residue

theorem registered_simple_window {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (floorS : ∀ p ∈ S, 5815 ≤ p)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 2223 →
      r ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ))
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (qprime : q.Prime) (qdiv : q ∣ n) (qone : n.factorization q = 1)
    (qlo : 2223 ≤ q) (qhi : q < 11629) :
    q = 3967 ∨ q = 7933 ∨ q = 8191 := by
  let simple : ℕ → Prop := fun t => t.Prime ∧ t ∣ n ∧ n.factorization t = 1
  have residues (t : ℕ) (hm : simple t) (lo : 2223 ≤ t) :
      t%2 ≠ 0 ∧ t%3 ≠ 0 ∧ t%5 ≠ 0 := by
    have away (p : ℕ) (prime : p.Prime) (lt : p < t) : t%p ≠ 0 := by
      intro eq
      exact (Nat.ne_of_lt lt) ((Nat.prime_dvd_prime_iff_eq prime hm.1).mp (Nat.dvd_of_mod_eq_zero eq))
    exact ⟨away 2 (by decide) (by omega),away 3 (by decide) (by omega),away 5 (by decide) (by omega)⟩
  have successorDiv (t : ℕ) (ht : simple t) : t+1 ∣ 2*n := by
    simpa [ht.2.2] using ufac hn ht.1 ht.2.1
  have noSquare (t r : ℕ) (ht : simple t) (hr : r.Prime) (hr2 : r ≠ 2)
      (low : r < 5815) : ¬r*r ∣ t+1 := by
    intro h
    have coprime : r.Coprime 2 := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
    have hn2 : r^2 ∣ 2*n := by simpa [pow_two] using dvd_trans h (successorDiv t ht)
    have hsq : r^2 ∣ n := (coprime.pow_left 2).dvd_of_dvd_mul_left hn2
    exact (Nat.not_le.mpr low) (floorS r ((hS r).mpr ⟨hr,hr2,hsq⟩))
  apply classification_of_successor_closure simple residues _ _ q ⟨qprime,qdiv,qone⟩ qlo qhi
  · intro t ht _ _
    exact ⟨noSquare t 31 ht (by decide) (by decide) (by decide),
      noSquare t 223 ht (by decide) (by decide) (by decide),
      noSquare t 607 ht (by decide) (by decide) (by decide),
      noSquare t 3967 ht (by decide) (by decide) (by decide)⟩
  · intro t ht tlo thi d dgt odd hd
    let r := d.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega : d ≠ 1)
    have hrd : r ∣ d := Nat.minFac_dvd _
    have hr2 : r ≠ 2 := by
      intro eq
      have := Nat.mod_eq_zero_of_dvd (eq ▸ hrd : 2 ∣ d)
      omega
    have hrt : r ∣ t+1 := dvd_trans hrd hd
    have hrn : r ∣ n := odd_dvd_of_two_mul hr hr2 (dvd_trans hrt (successorDiv t ht))
    have even : 2 ∣ t+1 := Nat.dvd_of_mod_eq_zero (by have := (residues t ht tlo).1; omega)
    have both : 2*r ∣ t+1 :=
      ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)).mul_dvd_of_dvd_of_dvd even hrt
    have half : 2*r ≤ t+1 := Nat.le_of_dvd (by omega) both
    have rlo : r < 5815 := by omega
    have rdata := simple_of_lt_floor hn hS floorS hr hr2 rlo hrn
    have noOther (u : ℕ) (up : u.Prime) (u2 : u ≠ 2) (ul : u < 2223)
        (ud : u ∣ n) (hit : r ∣ u+1) : False := by
      have udata := simple_of_lt_floor hn hS floorS up u2 (by omega) ud
      have tmem := Nat.mem_primeFactors.mpr ⟨ht.1,ht.2.1,hn.2.ne'⟩
      exact no_two_sources_of_simple_odd hn tmem udata.1 (by omega : t ≠ u)
        hr hr2 rdata.2 (by simpa [ht.2.2,Nat.add_comm] using hrt)
        (by simpa [udata.2,Nat.add_comm] using hit)
    refine ⟨r,hrd,?_⟩
    by_cases low : r < 2223
    · have list := small r hr hrn low
      simp only [mem_insert,mem_singleton] at list
      rcases list with he | he | he | he | he | he | he | he
      · exact False.elim (hr2 he)
      · exact False.elim (noOther 5 (by decide) (by decide) (by decide) h5 (by rw [he]; decide))
      · exact False.elim (noOther 19 (by decide) (by decide) (by decide) h19 (by rw [he]; decide))
      · exact False.elim (noOther 223 (by decide) (by decide) (by decide) h223 (by rw [he]; decide))
      · exact False.elim (noOther 607 (by decide) (by decide) (by decide) h607 (by rw [he]; decide))
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,rlo,by omega,hr,hrn,rdata.2⟩))
#print axioms registered_simple_window
end E1052SimpleWindow
