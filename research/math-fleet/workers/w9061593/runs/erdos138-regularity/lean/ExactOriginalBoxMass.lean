import FullOriginalTorusPartition

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- A true dependent partition preserves the total of each original
weight exactly. Each fiber can have a different shape and cardinality. -/
theorem sum_over_actual_dependent_cells {G I : Type*} [Fintype G] [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)] {V : Type*} [AddCommMonoid V]
    (place : ((i : I) × J i) → G) (bij : Function.Bijective place) (weight : G → V) :
    (∑ i, ∑ j, weight (place ⟨i,j⟩)) = ∑ x, weight x := by
  classical
  rw [← Fintype.sum_sigma (fun z => weight (place z))]
  exact Equiv.sum_comp (Equiv.ofBijective place bij) weight

/-- A full common-step grid gives exact mass preservation for every
family of original weights on the same partition. In particular, all
input marks and their signed empirical scores retain their true mass. -/
theorem exact_original_box_mass {p K n : ℕ} [Fact p.Prime]
    (kp : 0 < K) (fit : K ≤ p) (a : Fin n → ZMod p) (q : ZMod p) (nz : q ≠ 0) :
    ∃ len : Fin (p/K) → ℕ,
      (∀ b, K ≤ len b ∧ len b < 2*K ∧ b.val*K+len b ≤ p) ∧
      ∀ weight : (Fin n → ZMod p) → ℝ,
        (∑ b : Fin n → Fin (p/K), ∑ j : (i : Fin n) → Fin (len (b i)),
          weight (fun i => a i+q*(((b i).val*K+(j i).val : ℕ) : ZMod p))) =
          ∑ x, weight x := by
  obtain ⟨len, lengths, bij⟩ := full_original_torus_partition kp fit a q nz
  exact ⟨len, lengths, fun weight => sum_over_actual_dependent_cells _ bij weight⟩

end E138Regularity.Higher
