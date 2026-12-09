import Example27Primes
import PrimeWindows

namespace WilsonConcrete
open Finset

/-- A concrete level-27 overshoot satisfying the registered modulus window
and the stronger 26-prime product restriction. The extra odd prime 1579
produces a strictly earlier, explicitly factored 27-prime witness. -/
theorem cut_genuine_level27_window :
    let m : ℕ := 197945663474462475613748810268137989730
    let r : ℕ := 116431182179248680450031658440253681534
    (m*(m+1)).primeFactors.card=28 ∧
    (∀ T : Finset ℕ, T.card=27 → T ⊆ (m*(m+1)).primeFactors → 2*m+1 ≤ ∏ p ∈ T,p) ∧
    (∀ T : Finset ℕ, T.card=26 → T ⊆ (m*(m+1)).primeFactors → m+1 ≤ ∏ p ∈ T,p) ∧
    1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=27 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  let m : ℕ := 197945663474462475613748810268137989730
  let r : ℕ := 116431182179248680450031658440253681534
  let A : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,12095595558333584887,13911226572820458907}
  let U : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,1579}
  have pr : ∀ p ∈ A,p.Prime := by
    intro p h
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact prime_12095595558333584887 | exact prime_13911226572820458907 | decide +kernel
  have value : (∏ p ∈ A,p)=m*(m+1) := by decide +kernel
  have factors : (m*(m+1)).primeFactors=A := by
    rw [←value,Nat.primeFactors_prod pr]
  have Asize : A.card=28 := by decide +kernel
  have min27 : ∀ p ∈ A, 2*m+1 ≤ ∏ q ∈ A.erase p,q := by decide +kernel
  change (m*(m+1)).primeFactors.card=28 ∧ _ ∧ _ ∧ 1 ≤ r ∧ r < m ∧ _
  refine ⟨by rw [factors,Asize],?_,?_,by decide,by decide, U,by decide +kernel,?_,by decide +kernel⟩
  · intro T card sub
    rw [factors] at sub
    have one : (A\T).card=1 := by rw [Finset.card_sdiff_of_subset sub,Asize,card]
    obtain ⟨p,single⟩ := Finset.card_eq_one.mp one
    have diff : p ∈ A\T := by rw [single]; simp
    have outside := Finset.mem_sdiff.mp diff
    have same : T=A.erase p := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_erase.mpr ⟨fun e => outside.2 (e ▸ hx),sub hx⟩
      · intro hx
        by_contra missing
        have actual : x ∈ A\T := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hx).2,missing⟩
        rw [single] at actual
        exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp actual)
    rw [same]
    exact min27 p outside.1
  · intro T card sub
    have primeT : ∀ p ∈ T,p.Prime := fun p h => (Nat.mem_primeFactors.mp (sub h)).1
    have lower := WilsonCRT.prime_prefix_le 101 T
      (show ((range 102).filter Nat.Prime).card=T.card by rw [card]; decide +kernel) primeT
    exact (show m+1 ≤ ∏ p ∈ (range 102).filter Nat.Prime,p by decide +kernel).trans lower
  · intro p h
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms cut_genuine_level27_window
end WilsonConcrete
