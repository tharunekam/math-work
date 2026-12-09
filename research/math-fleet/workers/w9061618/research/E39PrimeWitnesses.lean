import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
import AlterationCount

namespace DenseSidon.MixedRadix.PrimeWindow
open Finset

/-- All candidate smaller primes at a fixed height, including either endpoint. -/
def candidates (bits top : ℕ) : Finset ℕ :=
  (Nat.primesLE top).filter fun p => 2^bits ≤ p

theorem mem_candidates {bits top p : ℕ} :
    p ∈ candidates bits top ↔ p.Prime ∧ 2^bits ≤ p ∧ p ≤ top := by
  simp only [candidates,Finset.mem_filter,Nat.mem_primesLE]
  tauto

/-- Each selected prime contributes at least `bits` binary places to the
primorial. This gives an explicit upper count without a limiting argument. -/
theorem count (bits top : ℕ) :
    bits * (candidates bits top).card ≤ 2*top := by
  let ps := candidates bits top
  have lower : (2^bits)^ps.card ≤ ∏ p ∈ ps, p := by
    calc
      _ = ∏ _p ∈ ps, 2^bits := by rw [Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod' fun p hp => (mem_candidates.mp hp).2.1
  have upper : (∏ p ∈ ps, p) ≤ primorial top := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_le_prod_of_subset_of_one_le'
      (show ps ⊆ Nat.primesLE top from Finset.filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primesLE hp).pos)
  have powers : 2^(bits*ps.card) ≤ 2^(2*top) := calc
    _ = (2^bits)^ps.card := pow_mul _ _ _
    _ ≤ primorial top := lower.trans upper
    _ ≤ 4^top := primorial_le_four_pow top
    _ = 2^(2*top) := (pow_mul (2 : ℕ) 2 top).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powers

noncomputable def labels (bits top : ℕ) : List ℕ := (candidates bits top).toList

theorem mem_labels {bits top p : ℕ} :
    p ∈ labels bits top ↔ p.Prime ∧ 2^bits ≤ p ∧ p ≤ top := by
  simpa only [labels,Finset.mem_toList] using (mem_candidates (bits:=bits) (top:=top) (p:=p))

theorem label_charge (bits top : ℕ) : bits*(labels bits top).length ≤ 2*top := by
  simpa only [labels,Finset.length_toList] using count bits top

/-- The actual divisibility lists admit a factor equal to the bit-length
of the smallest allowed low prime, before the common modulus is cancelled. -/
theorem collision_charge (q r A B bits : ℕ) :
    (collisionList q r (A*B/q) (A/r) (labels bits B)).length * (q*r) * bits ≤
      8*((A*A)*(B*B)) := by
  have qbound := Nat.div_mul_le_self (A*B) q
  have rbound := Nat.div_mul_le_self A r
  have labelBound := label_charge bits B
  have product := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul qbound rbound) labelBound)
  rw [collisionList_length]
  calc
    _ = 4*((A*B/q*q)*(A/r*r))*(bits*(labels bits B).length) := by ring
    _ ≤ 4*((A*B)*A)*(2*B) := by simpa only [Nat.mul_assoc] using product
    _ = _ := by ring

end DenseSidon.MixedRadix.PrimeWindow
#print axioms DenseSidon.MixedRadix.PrimeWindow.count
#print axioms DenseSidon.MixedRadix.PrimeWindow.mem_labels
#print axioms DenseSidon.MixedRadix.PrimeWindow.label_charge
#print axioms DenseSidon.MixedRadix.PrimeWindow.collision_charge
