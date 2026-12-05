import CyclotomicSupplierPartition
import SeedForestSlotProducts

/-! Exact component identities for any refinement of the two actual unitary
seeds. Given the integer balance, the ordinary-prime forest is constructed
once, before any choice of labels for the seed prime factors. -/

namespace UnitaryCyclotomicPartition

open scoped BigOperators
open SeedForestSuppliers
open SeedForestSlotProducts (parent)
open CyclotomicSupplierPartition (label)

private theorem parent_eq {s : Bool ⊕ ℕ} {p : ℕ} :
    parent s = some p ↔ s = Sum.inr p := by
  cases s <;> simp [parent]

/-- A single forest realizes all partitions of the roots of the two seeds.
The explicit supplier divisibility specification identifies the roots to which
any proposed cyclotomic label is assigned. -/
theorem partitions_of_balance (P : Finset ℕ) (a e : ℕ)
    (primes : ∀ p ∈ P, p.Prime) (awayTwo : ∀ p ∈ P, p ≠ 2)
    (away53 : ∀ p ∈ P, p ≠ 53) (ha : ¬ 13 ∣ a)
    (balance : (2 ^ a + 1) * (53 ^ e + 1) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 53 ^ e * ∏ p ∈ P, p) :
    ∃ supplier : ℕ → Bool ⊕ ℕ,
      (∀ q ∈ P, Supplies P (2 ^ a + 1) ((53 ^ e + 1) / 2) q (supplier q)) ∧
      ∀ root : ℕ → ℕ,
        let c := label (fun q => parent (supplier q)) root (1 + ∑ p ∈ P, p)
        (∀ j : ℕ,
          let S := P.filter (fun q => c q = j)
          (∏ q ∈ P.filter (fun q => parent (supplier q) = none ∧ root q = j), (q : ℚ)) *
            (∏ p ∈ S, ((p : ℚ) + 1) / (p : ℚ)) =
            (2 : ℚ) ^ (∑ p ∈ S, (p + 1).factorization 2) *
              53 ^ (∑ p ∈ S, (p + 1).factorization 53)) ∧
        (∑ j ∈ P.image c, ∑ p ∈ P.filter (fun q => c q = j), (p + 1).factorization 53) = e := by
  classical
  obtain ⟨supplier, spec, step⟩ := suppliers_of_unitary_balance P a e primes awayTwo away53 balance
  refine ⟨supplier, spec, ?_⟩
  intro root
  let top := 1 + ∑ p ∈ P, p
  let par (q : ℕ) := parent (supplier q)
  let c := label par root top
  have bound (p : ℕ) (hp : p ∈ P) : p < top := by
    have h : p ≤ ∑ q ∈ P, q := Finset.single_le_sum (fun q _ => Nat.zero_le q) hp
    dsimp [top]
    omega
  have edge (q : ℕ) (hq : q ∈ P) (p : ℕ) (he : par q = some p) : p ∈ P ∧ q < p :=
    step q hq p (parent_eq.mp he)
  have factor (p : ℕ) (hp : p ∈ P) : (p : ℚ) + 1 =
      ((2 : ℚ) ^ (p + 1).factorization 2 * 53 ^ (p + 1).factorization 53) *
        ∏ q ∈ P.filter (fun q => par q = some p), (q : ℚ) := by
    have hs : Sum.inr p ∈ slots P := by simp [slots, Finset.mem_image, hp]
    have hf := SeedForestSlotProducts.slot_factorization P a e primes awayTwo away53
      balance supplier spec hs
    have fibers : P.filter (fun q => par q = some p) = P.filter (fun q => supplier q = Sum.inr p) := by
      ext q
      simp only [Finset.mem_filter, par, parent_eq]
    rw [fibers]
    change p + 1 = 2 ^ (p + 1).factorization 2 * 53 ^ (p + 1).factorization 53 *
      ∏ q ∈ P.filter (fun q => supplier q = Sum.inr p), q at hf
    exact_mod_cast hf
  constructor
  · intro j
    exact CyclotomicSupplierPartition.component_identity P par root _ _ top bound
      (fun p hp => (primes p hp).ne_zero) edge factor j
  · exact (CyclotomicSupplierPartition.total_exponent P c (fun p => (p + 1).factorization 53)).trans
      (SeedForestAllocation.internal_53_total P a e primes away53 ha balance)

end UnitaryCyclotomicPartition
