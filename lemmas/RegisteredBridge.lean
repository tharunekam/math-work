import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
import OrdinaryProduct
import Mathlib.Tactic.NormNum.Prime

/-! Derive the ordinary-prime product divisibility from the registered H3 hypotheses. -/

namespace OrdinaryProduct
open Finset

/-- The initial residual divisibility from the registered H3 hypotheses. -/
theorem from_registered {n w z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forced : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (v : 128 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z,w} : Finset ℕ))
    (∏ p ∈ P \ known, strip w z (p+1)) ∣ labels * (∏ p ∈ P \ known, p) := by
  let K : Finset ℕ := {z,w}
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ K)
  let N := (n.primeFactors.erase 2).filter (fun p => p ∈ K)
  have hS (q : ℕ) : q ∈ K ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := by
    simpa [K,or_comm] using (rep q).symm
  obtain ⟨hw,hw2,_⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨hz,hz2,_⟩ := (rep z).mpr (Or.inr rfl)
  have simple (p : ℕ) (mp : p ∈ n.primeFactors) (n2 : p ≠ 2) (nk : p ∉ K) :
      n.factorization p = 1 := by
    have out : p ≠ z ∧ p ≠ w := by simpa [K] using nk
    exact OMA.Erdos1052HighSupplier.simple_of_not_kernel unit hS (Nat.prime_of_mem_primeFactors mp)
      n2 (Nat.dvd_of_mem_primeFactors mp) out.1 out.2
  have eqn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance unit
    (dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)) simple
  have ordinary (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ w ∧ p ≠ z := by
    obtain ⟨hp',out⟩ := Finset.mem_filter.mp hp
    have ne : p ≠ z ∧ p ≠ w := by simpa [K] using out
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp'), Finset.ne_of_mem_erase hp', ne.2, ne.1⟩
  have members (p : ℕ) (hp : p ∈ N) : p = w ∨ p = z := by
    simpa [K,or_comm] using (Finset.mem_filter.mp hp).2
  have incl : known ⊆ P := by
    intro p hp
    have vals : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 := by simpa [known] using hp
    have small : p ≤ 607 := by omega
    have nottwo : p ≠ 2 := by omega
    have isprime : p.Prime := by
      rcases vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    have hdvd := forced p (by simpa using vals)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_erase.mpr ⟨nottwo,Nat.mem_primeFactors.mpr ⟨isprime,hdvd,unit.2.ne'⟩⟩,
      by simp [K]; omega⟩
  exact initial (e := n.factorization) hw hz hw2 hz2 (by omega) ordinary members incl eqn

#print axioms from_registered

end OrdinaryProduct
