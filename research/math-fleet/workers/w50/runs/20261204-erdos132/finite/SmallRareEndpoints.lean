import FrequencyBudget
import EvenRareExcess
import LatticeRareExamples
import MidteenRareExamples

namespace Erdos132.SmallRareEndpoints

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances minRareCount)
open scoped Classical

noncomputable def width (A : Finset Plane) : Nat :=
  (A.offDiag.image (fun p => dist p.1 p.2)).card

def Narrow (n k r : Nat) : Prop :=
  ∀ A : Finset Plane, A.card=n → width A ≤ k → r ≤ (rareDistances A).card

private theorem individual (A : Finset Plane) {n : Nat} (size : A.card=n) :
    minRareCount n ≤ (rareDistances A).card := by
  unfold minRareCount
  apply csInf_le
  · exact ⟨0,fun _ _ => Nat.zero_le _⟩
  · exact ⟨A,size,rfl⟩

/-- Once an r-valued example and the large-spectrum bound are established,
the remaining exact minimum is equivalent to a restricted geometric statement. -/
theorem exact_iff {n k r : Nat}
    (model : ∃ A : Finset Plane, A.card=n ∧ (rareDistances A).card=r)
    (wide : ∀ A : Finset Plane, A.card=n → k<width A → r ≤ (rareDistances A).card) :
    minRareCount n=r ↔ Narrow n k r := by
  obtain ⟨B,sites,labels⟩ := model
  constructor
  · intro eq A size _
    exact eq ▸ individual A size
  · intro bounded
    apply Nat.le_antisymm
    · rw [← labels]
      exact individual B sites
    · unfold minRareCount
      apply le_csInf
      · exact ⟨r,B,sites,labels⟩
      · rintro x ⟨A,size,rfl⟩
        by_cases h : width A ≤ k
        · exact bounded A size h
        · exact wide A size (Nat.lt_of_not_ge h)

/-- For odd cardinality the counting estimate gives the precise finite
spectrum cutoff r+m−2 for proving r rare lengths. -/
theorem odd_cutoff {m k r : Nat} (large : 1 ≤ m) (room : r+m ≤ k+2)
    (example_set : ∃ A : Finset Plane, A.card=2*m+1 ∧ (rareDistances A).card=r) :
    minRareCount (2*m+1)=r ↔ Narrow (2*m+1) k r := by
  apply exact_iff example_set
  intro A size high
  have count := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change width A < (rareDistances A).card + A.card/2 at count
  omega

theorem even_cutoff {m : Nat}
    (example_set : ∃ A : Finset Plane, A.card=2*m ∧ (rareDistances A).card=3) :
    minRareCount (2*m)=3 ↔ Narrow (2*m) m 3 := by
  apply exact_iff example_set
  intro A size many
  exact Erdos132.FrequencyBudget.three_rare_of_even_wide A m size many

/-- All witnesses are actual Euclidean lattice sets. These six equivalences
have no geometric classification hypotheses. -/
theorem exact_ranges :
    (minRareCount 11=2 ↔ Narrow 11 5 2) ∧
    (minRareCount 12=3 ↔ Narrow 12 6 3) ∧
    (minRareCount 13=3 ↔ Narrow 13 7 3) ∧
    (minRareCount 14=3 ↔ Narrow 14 7 3) ∧
    (minRareCount 15=3 ↔ Narrow 15 8 3) ∧
    (minRareCount 16=3 ↔ Narrow 16 8 3) := by
  obtain ⟨a,b,c⟩ := Erdos132.LatticeRareExamples.exact_counts
  obtain ⟨d,e,f⟩ := Erdos132.MidteenRareExamples.exact_counts
  exact ⟨odd_cutoff (m:=5) (by decide) (by decide) ⟨_,a⟩,
    even_cutoff (m:=6) ⟨_,b⟩,odd_cutoff (m:=6) (by decide) (by decide) ⟨_,c⟩,
    even_cutoff (m:=7) ⟨_,d⟩,odd_cutoff (m:=7) (by decide) (by decide) ⟨_,e⟩,
    even_cutoff (m:=8) ⟨_,f⟩⟩

end Erdos132.SmallRareEndpoints
#print axioms Erdos132.SmallRareEndpoints.exact_iff
#print axioms Erdos132.SmallRareEndpoints.odd_cutoff
#print axioms Erdos132.SmallRareEndpoints.even_cutoff
#print axioms Erdos132.SmallRareEndpoints.exact_ranges
