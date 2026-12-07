import TenHereditaryCoverage
import EvenRareExcess
import OddRareMass
import LatticeRareExamples

namespace Erdos132.TenPhysicalProfile
open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.TwelveTriangular (lengths lengths_mono)
open OMA.S_erdos_132 (rareDistances pairMultiplicity minRareCount)
noncomputable section
open scoped Classical BigOperators

theorem twelve_of_hereditary {s6 s7 s8 s9 : List Nat}
    (six : FiveHereditary.Covers 6 s6) (s67 : FiveHereditary.Step 6 s6 s7)
    (s78 : FiveHereditary.Step 7 s7 s8) (s89 : FiveHereditary.Step 8 s8 s9)
    (s910 : FiveHereditary.Step 9 s9 FiveHereditary.tenModels)
    (A : Finset Plane) (size : A.card=12) : 2≤(rareDistances A).card :=
  twelve_of_ten_tables (FiveHereditary.ten_of_hereditary six s67 s78 s89 s910) A size

theorem three_of_five (cover : TenTableCoverage) (A : Finset Plane) (size : A.card=12)
    (few : (lengths A).card≤5) : 3≤(rareDistances A).card := by
  classical
  apply Erdos132.TwelveTriangular.three_of_deletion_types size few
  intro z hz
  have n : (A.erase z).card=11 := by rw [card_erase_of_mem hz,size]
  obtain ⟨C,sub,ten⟩ := exists_subset_card_eq (show 10≤(A.erase z).card by omega)
  have lo : 5≤(lengths (A.erase z)).card :=
    (Erdos132.NineTenComplete.nine_and_ten.2 C ten).1.trans (card_le_card (lengths_mono sub))
  have hi := (card_le_card (lengths_mono (erase_subset z A))).trans few
  exact ⟨lo,eleven_of_ten_word_coverage (word_coverage_of_tables cover) _ n (Nat.le_antisymm hi lo)⟩

/-- Any failure of the sharp lower bound must occur with precisely six
distances. Its two rare colours consume at most fourteen unordered pairs. -/
theorem six_distance_residual (cover : TenTableCoverage) (A : Finset Plane) (size : A.card=12)
    (small : (rareDistances A).card≤2) :
    (lengths A).card=6 ∧ (rareDistances A).card=2 ∧
      (∑ d∈rareDistances A, pairMultiplicity A d)≤14 := by
  classical
  have two := twelve_of_ten_tables cover A size
  have low : 5<(lengths A).card := by
    by_contra! h
    have := three_of_five cover A size h
    omega
  have high : (lengths A).card≤6 := by
    by_contra! h
    have := Erdos132.FrequencyBudget.three_rare_of_even_wide A 6 size h
    omega
  have count : (lengths A).card=6 := by omega
  have rare : (rareDistances A).card=2 := by omega
  have sub : rareDistances A⊆lengths A := filter_subset _ _
  have partition := card_sdiff_add_card_eq_card sub
  have four : (lengths A \ rareDistances A).card=4 := by omega
  have budget := Erdos132.FrequencyBudget.weighted_rare_budget A
  change 2*(A.card+1)*(lengths A \ rareDistances A).card+
    2*(∑ d∈rareDistances A,pairMultiplicity A d)≤A.card*(A.card-1) at budget
  rw [size,four] at budget
  exact ⟨count,rare,by omega⟩

/-- The twelve-site triangular lattice attains three. Under the ten-site
classification, testing only six-distance sets is equivalent to sharpness. -/
theorem minimum_eq_three_iff (cover : TenTableCoverage) :
    minRareCount 12=3 ↔ ∀ A : Finset Plane, A.card=12 → (lengths A).card=6 →
      3≤(rareDistances A).card := by
  let values : Set ℕ := {k | ∃ A : Finset Plane, A.card=12 ∧ (rareDistances A).card=k}
  have hit : 3∈values := ⟨LatticeRareExamples.physical LatticeRareExamples.twelve,
    LatticeRareExamples.exact_counts.2.1⟩
  change sInf values=3 ↔ _
  constructor
  · intro eq A size _
    rw [←eq]
    apply csInf_le (s:=values) ⟨0,fun _ _ => Nat.zero_le _⟩
    exact ⟨A,size,rfl⟩
  · intro test
    apply le_antisymm (csInf_le (s:=values) ⟨0,fun _ _ => Nat.zero_le _⟩ hit)
    apply le_csInf ⟨3,hit⟩
    rintro k ⟨A,size,rfl⟩
    by_contra! few
    have counter := six_distance_residual cover A size (by omega)
    have bound := test A size counter.1
    omega

end
end Erdos132.TenPhysicalProfile

#print axioms Erdos132.TenPhysicalProfile.twelve_of_hereditary
#print axioms Erdos132.TenPhysicalProfile.six_distance_residual
#print axioms Erdos132.TenPhysicalProfile.minimum_eq_three_iff
