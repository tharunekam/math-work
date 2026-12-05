import PrimitivePointSieve
import Mathlib.Algebra.BigOperators.Associated

/-! Translate squarefree divisor counts from cyclic covers into the finite sieve. -/

namespace W91.SquarefreeDivisorSieve

open W91.PrimitivePointSieve

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Simultaneous divisibility by distinct primes is divisibility by their
product. This identifies the finite intersections with the classes counted by a cover. -/
theorem intersection_eq_product (f : α → ℕ) (B : Finset ℕ)
    (hprime : ∀ p ∈ B, p.Prime) :
    B.inf (divisibleClass f) = divisibleClass f (∏ p ∈ B, p) := by
  classical
  apply le_antisymm
  · intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Finset.prod_primes_dvd (f a) (fun p hp => (hprime p hp).prime) ?_⟩
    intro p hp
    have hb : a ∈ divisibleClass f p := (Finset.inf_le (f := divisibleClass f) hp) ha
    exact (Finset.mem_filter.mp hb).2
  · apply Finset.le_inf
    intro p hp a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.dvd_prod_of_mem (fun i : ℕ => i) hp).trans (Finset.mem_filter.mp ha).2⟩

private theorem reciprocal_product (B : Finset ℕ) :
    (∏ p ∈ B, (p:ℝ)⁻¹) = (((∏ p ∈ B, p) : ℕ) : ℝ)⁻¹ := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert p B hp ih => simp [Finset.prod_insert,hp,ih,mul_comm]

/-- One error estimate per divisor, with d presented as the product of its
distinct primes, gives an actual primitive point outside the exceptions. -/
theorem exists_of_divisor_counts {G : Type*} [Monoid G] (g : G) (m : ℕ) (hm : m ≠ 0)
    (hg : orderOf g = m) (f : α → ℕ) (P T : Finset ℕ)
    (hpartition : P ∪ T = m.primeFactors) (hdisjoint : Disjoint P T)
    (exc : Finset α) (Q E : ℝ)
    (hc : ∀ B ⊆ m.primeFactors,
      |((divisibleClass f (∏ p ∈ B, p)).card:ℝ) -
        Q / (((∏ p ∈ B, p):ℕ):ℝ)| ≤ E)
    (hmargin : ((T.card:ℝ)+1) * (2:ℝ)^P.card * E + (exc.card:ℝ) <
      (Q * ∏ p ∈ P, (1-(p:ℝ)⁻¹)) * (1-∑ p ∈ T, (p:ℝ)⁻¹)) :
    ∃ a : α, a ∉ exc ∧ orderOf (g^(f a)) = m := by
  classical
  have hs (B : Finset ℕ) (hB : B ⊆ m.primeFactors) :
      |((B.inf (divisibleClass f)).card:ℝ) -
        Q * ∏ p ∈ B, (p:ℝ)⁻¹| ≤ E := by
    have hp : ∀ p ∈ B, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hB hp)).1
    rw [intersection_eq_product f B hp,reciprocal_product B]
    simpa only [div_eq_mul_inv] using hc B hB
  have hP : P ⊆ m.primeFactors := fun _ hp => hpartition ▸ Finset.mem_union_left T hp
  have hT : T ⊆ m.primeFactors := fun _ ht => hpartition ▸ Finset.mem_union_right P ht
  apply exists_point_of_order g m hm hg f P T
    (fun p hp => Finset.mem_union.mp (hpartition.symm ▸ hp)) exc Q E
  · intro B hB
    exact hs B ((Finset.mem_powerset.mp hB).trans hP)
  · intro i hi B hB
    have hBP := Finset.mem_powerset.mp hB
    have hiB : i ∉ B := fun hi' => Finset.disjoint_left.mp hdisjoint (hBP hi') hi
    have hIP : insert i B ⊆ m.primeFactors :=
      Finset.insert_subset (hT hi) (hBP.trans hP)
    have h := hs (insert i B) hIP
    rw [Finset.inf_insert,Finset.prod_insert hiB] at h
    change |((divisibleClass f i ∩ B.inf (divisibleClass f)).card:ℝ) -
      Q*((i:ℝ)⁻¹ * ∏ p ∈ B, (p:ℝ)⁻¹)| ≤ E at h
    simpa only [Finset.inter_comm,mul_assoc] using h
  · exact hmargin

end W91.SquarefreeDivisorSieve
