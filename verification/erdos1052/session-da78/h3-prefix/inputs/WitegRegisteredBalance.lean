import Mathlib.Tactic.NormNum.Prime
import RegisteredBridge
import WitegBalanceRoot
import Mathlib.Data.Finset.Sort

/-! The exact abundance balance at the root of the H3 traversal, derived
from the pinned registered unitary kernel equation. -/
namespace WitegRegisteredBalance
open Finset WitegBalance WitegForest

private theorem sorted_product (S : Finset ℕ) (f : ℕ → ℕ) :
    (S.sort.map f).prod = ∏ p ∈ S, f p := by
  simpa only [Finset.sort_toFinset] using (List.prod_toFinset f (S.sort_nodup (· ≤ ·))).symm

/-- The actual sorted remaining ordinary primes, and the three true prime
powers of n, give the initial normalized balance required by the traversal. -/
theorem from_registered {n w z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (wlo : 2100 ≤ w) (whi : w ≤ 24989) (zlo : 54525953 ≤ z)
    (forcedDiv : ∀ q ∈ ([3,5,7,19,31,223,607] : List ℕ), q ∣ n)
    (binary : 128 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z,w} : Finset ℕ))
    let Q := (P \ OrdinaryProduct.known).sort
    let u := 2 ^ n.factorization 2
    let v := w ^ n.factorization w
    let t := z ^ n.factorization z
    Balanced Fraction.one Q ((u+1)*(v+1)*(t+1)) (u*v*t) 4196191 4194304 := by
  let K : Finset ℕ := {z,w}
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ K)
  let N := (n.primeFactors.erase 2).filter (fun p => p ∈ K)
  let Q := (P \ OrdinaryProduct.known).sort
  let u := 2 ^ n.factorization 2
  let v := w ^ n.factorization w
  let t := z ^ n.factorization z
  have hzw : z ≠ w := by omega
  have hS (q : ℕ) : q ∈ K ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n := by
    simpa [K,or_comm] using (rep q).symm
  have simple (p : ℕ) (mem : p ∈ n.primeFactors) (ne2 : p ≠ 2) (out : p ∉ K) :
      n.factorization p = 1 := by
    have apart : p ≠ z ∧ p ≠ w := by simpa [K] using out
    exact OMA.Erdos1052HighSupplier.simple_of_not_kernel unit hS (Nat.prime_of_mem_primeFactors mem)
      ne2 (Nat.dvd_of_mem_primeFactors mem) apart.1 apart.2
  have same : N = K := by
    ext p
    constructor
    · exact fun hp => (Finset.mem_filter.mp hp).2
    · intro pk
      obtain ⟨prime,p2,square⟩ := (hS p).mp pk
      have dv : p ∣ n := dvd_trans (show p ∣ p^2 by rw [pow_two]; exact Nat.dvd_mul_right _ _) square
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨p2,Nat.mem_primeFactors.mpr ⟨prime,dv,unit.2.ne'⟩⟩,pk⟩
  have includes : OrdinaryProduct.known ⊆ P := by
    intro q hq
    have vals : q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 := by
      simpa [OrdinaryProduct.known] using hq
    have limit : q ≤ 607 := by omega
    have prime : q.Prime := by
      rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
    have dvd := forcedDiv q (by simpa using vals)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨by omega,Nat.mem_primeFactors.mpr ⟨prime,dvd,unit.2.ne'⟩⟩,by simp [K]; omega⟩
  have pos (q : ℕ) (hq : q ∈ Q) : 0 < q := by
    have before := (Finset.mem_sort (· ≤ ·)).mp hq
    have ordinary := (Finset.mem_sdiff.mp before).1
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ordinary).1)).pos
  have np : (∏ p ∈ P, (p+1)) = (Q.map Nat.succ).prod*(forced.map Nat.succ).prod := by
    have first : (Q.map Nat.succ).prod = ∏ p ∈ P \ OrdinaryProduct.known, (p+1) := by
      simpa only [Nat.succ_eq_add_one] using
        sorted_product (P \ OrdinaryProduct.known) Nat.succ
    have second : (forced.map Nat.succ).prod = ∏ p ∈ OrdinaryProduct.known, (p+1) := by decide +kernel
    rw [first, second, Finset.prod_sdiff includes]
  have dp : (∏ p ∈ P, p) = Q.prod*forced.prod := by
    have first : Q.prod = ∏ p ∈ P \ OrdinaryProduct.known, p := by
      simpa only [List.map_id_fun,id_eq] using sorted_product (P \ OrdinaryProduct.known) id
    have second : forced.prod = ∏ p ∈ OrdinaryProduct.known, p := by decide +kernel
    rw [first, second, Finset.prod_sdiff includes]
  have nn : (∏ q ∈ N, (1+q^n.factorization q)) = (v+1)*(t+1) := by
    rw [same]
    simp [K,v,t,hzw,Nat.add_comm,Nat.mul_comm]
  have nd : (∏ q ∈ N, q^n.factorization q) = v*t := by
    rw [same]
    simp [K,v,t,hzw,Nat.mul_comm]
  have equation := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance unit
    (dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)) simple
  change (u+1)*(∏ q ∈ N,(1+q^n.factorization q))*(∏ p ∈ P,(p+1)) =
    2^(n.factorization 2+1)*(∏ q ∈ N,q^n.factorization q)*(∏ p ∈ P,p) at equation
  apply initial_of_unitary_kernel (pow_pos (by decide : 0 < (2 : ℕ)) _)
    (pow_pos (by omega : 0 < w) _) (pow_pos (by omega : 0 < z) _) pos
  simpa only [nn,nd,np,dp,Nat.pow_succ,u,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using equation

#print axioms from_registered
end WitegRegisteredBalance
