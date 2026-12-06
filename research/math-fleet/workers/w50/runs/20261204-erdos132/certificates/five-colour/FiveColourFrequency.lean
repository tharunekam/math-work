import FiveColourCatalogue
import OddRareMass

/- The arguments use only the official distance multiplicities. -/
namespace Erdos132.FiveColourFrequency

open Finset
open scoped Classical
open OMA.S_erdos_132
open Erdos132.FiveColourCatalogue

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev spectrum (A : Finset Plane) :=
  A.offDiag.image (fun x => dist x.1 x.2)

/-- A spectrum above half the even site count costs one additional rare label. -/
theorem even_surplus (A : Finset Plane) (m : ℕ) (hm : 0 < m)
    (size : A.card = 2*m) (many : m < (spectrum A).card) :
    (spectrum A).card + 2 ≤ (rareDistances A).card + m := by
  classical
  let D := spectrum A
  let R := rareDistances A
  let f := (D \ R).card
  change m < D.card at many
  change D.card + 2 ≤ R.card + m
  have sub : R ⊆ D := filter_subset _ _
  have part : f + R.card = D.card := card_sdiff_add_card_eq_card sub
  have mass : R.card ≤ ∑ d ∈ R, pairMultiplicity A d := by
    calc
      R.card = ∑ _d ∈ R, 1 := by simp
      _ ≤ _ := sum_le_sum (fun d hd => (mem_filter.mp hd).2.1)
  have budget := Erdos132.FrequencyBudget.weighted_rare_budget A
  change 2*(A.card+1)*f + 2*(∑ d ∈ R, pairMultiplicity A d) ≤ A.card*(A.card-1) at budget
  have total : 2*A.card*f + 2*D.card ≤ A.card*(A.card-1) := by
    calc
      _ = 2*(A.card+1)*f + 2*R.card := by rw [← part]; ring
      _ ≤ 2*(A.card+1)*f + 2*(∑ d ∈ R, pairMultiplicity A d) := by omega
      _ ≤ _ := budget
  cases m with
  | zero => omega
  | succ u =>
    by_contra! bad
    have hf : u ≤ f := by omega
    have hc : (u+1)+1 ≤ D.card := by omega
    have prod := Nat.add_le_add (Nat.mul_le_mul_left (2*(2*(u+1))) hf)
      (Nat.mul_le_mul_left 2 hc)
    have pred : 2*(u+1)-1 = 2*u+1 := by omega
    rw [size, pred] at total
    have ringId : 2*(2*(u+1))*u + 2*((u+1)+1) =
        (2*(u+1))*(2*u+1)+2 := by ring
    rw [ringId] at prod
    omega

/-- Six or more realized distances force three rare distances at both sizes. -/
theorem three_of_six (A : Finset Plane) (size : A.card = 9 ∨ A.card = 10)
    (many : 6 ≤ (spectrum A).card) : 3 ≤ (rareDistances A).card := by
  rcases size with h | h
  · have budget := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
    change (spectrum A).card < (rareDistances A).card + A.card / 2 at budget
    omega
  · have budget := even_surplus A 5 (by decide) (by omega) (by omega)
    omega

/-- Physical length labels with the counted histogram transfer finitary lightness
to the original unoriented Euclidean multiplicity. -/
theorem three_of_histogram {A : Finset Plane} {row : Row} (label : Fin 5 → ℝ)
    (inj : Function.Injective label) (used : ∀ i, label i ∈ spectrum A)
    (counts : ∀ i, pairMultiplicity A (label i) = row.count i.val)
    (valid : ThreeLight A.card row) : 3 ≤ (rareDistances A).card := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := valid
  have member (i : Fin 5) (hi : light A.card row i) : label i ∈ rareDistances A := by
    exact mem_filter.mpr ⟨used i, (counts i).symm ▸ hi⟩
  have sub : {label a, label b, label c} ⊆ rareDistances A := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact member a ha
    · exact member b hb
    · exact member c hc
  have h := card_le_card sub
  simpa [inj.ne hab, inj.ne hac, inj.ne hbc] using h

end Erdos132.FiveColourFrequency

#print axioms Erdos132.FiveColourFrequency.even_surplus
#print axioms Erdos132.FiveColourFrequency.three_of_six
#print axioms Erdos132.FiveColourFrequency.three_of_histogram
