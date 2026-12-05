import OddScarceCore
import Mathlib.Data.Finset.Max

namespace Erdos132.OddSpectrumBoundary

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)

/-- On the boundary R = D - m + 1, the total rare mass is at most m+2
independently of how many more than m distances the set determines. -/
theorem boundary_mass {A : Finset Plane} {m c : Nat} (hm : 1 ≤ m)
    (sites : A.card=2*m+1) (wide : m+c ≤ (spectrum A).card)
    (few : (rareDistances A).card ≤ c+1) :
    (spectrum A).card=m+c ∧ (rareDistances A).card=c+1 ∧
    (∑ d ∈ rareDistances A, pairMultiplicity A d) ≤ m+2 := by
  classical
  have base := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card < (rareDistances A).card+A.card/2 at base
  have width : (spectrum A).card=m+c := by omega
  have count : (rareDistances A).card=c+1 := by omega
  refine ⟨width,count,?_⟩
  have sub : rareDistances A ⊆ spectrum A := filter_subset _ _
  have split := card_sdiff_add_card_eq_card sub
  have budget := Erdos132.FrequencyBudget.weighted_rare_budget A
  change 2*(A.card+1)*(spectrum A \ rareDistances A).card+
    2*(∑ d ∈ rareDistances A, pairMultiplicity A d) ≤ A.card*(A.card-1) at budget
  cases m with
  | zero => omega
  | succ q =>
    have common : (spectrum A \ rareDistances A).card=q := by omega
    rw [sites,common] at budget
    have pred : 2*(q+1)+1-1=2*(q+1) := by omega
    have room : (2*(q+1)+1)*(2*(q+1))=
        2*((2*(q+1)+1)+1)*q+2*((q+1)+2) := by ring
    rw [pred,room] at budget
    omega

/-- Averaging over an arbitrary nonempty palette yields an actual colour. -/
theorem cheapest (A : Finset Plane) (T : Finset ℝ) (ne : T.Nonempty) :
    ∃ d ∈ T, pairMultiplicity A d ≤ (∑ k ∈ T,pairMultiplicity A k)/T.card := by
  classical
  obtain ⟨d,hd,low⟩ := T.exists_min_image (pairMultiplicity A) ne
  refine ⟨d,hd,(Nat.le_div_iff_mul_le (card_pos.mpr ne)).mpr ?_⟩
  have bound : (∑ _k ∈ T,pairMultiplicity A d) ≤ ∑ k ∈ T,pairMultiplicity A k :=
    sum_le_sum (fun k hk => low k hk)
  simpa [Nat.mul_comm] using bound

/-- The large subconfiguration explicitly loses one colour. This includes
every positive odd cardinality at least three and every excess c. -/
theorem core {A : Finset Plane} {m c : Nat} (hm : 1 ≤ m)
    (sites : A.card=2*m+1) (wide : m+c ≤ (spectrum A).card)
    (few : (rareDistances A).card ≤ c+1) :
    ∃ d ∈ rareDistances A, ∃ B ⊆ A,
      B.card=2*m+1-(m+2)/(c+1) ∧ d∉spectrum B ∧ (spectrum B).card < m + c := by
  classical
  obtain ⟨width,number,mass⟩ := boundary_mass hm sites wide few
  have inhabited : (rareDistances A).Nonempty := card_pos.mp (by omega)
  obtain ⟨d,hd,small⟩ := cheapest A (rareDistances A) inhabited
  rw [number] at small
  have cheap := small.trans (Nat.div_le_div_right mass)
  have inexpensive : (m+2)/(c+1) ≤ m+2 := Nat.div_le_self _ _
  obtain ⟨B,sub,size,miss,cut⟩ := Erdos132.OddScarceCore.erase_sparse_colour
    (A:=A) (n:=2*m+1-(m+2)/(c+1)) ((mem_filter.mp hd).1) cheap (by omega)
  exact ⟨d,hd,B,sub,size,miss,width ▸ cut⟩

end Erdos132.OddSpectrumBoundary
#print axioms Erdos132.OddSpectrumBoundary.boundary_mass
#print axioms Erdos132.OddSpectrumBoundary.cheapest
#print axioms Erdos132.OddSpectrumBoundary.core
