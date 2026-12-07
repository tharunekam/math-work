import PinnedIncidences

namespace Erdos132.FrequentTripleCentres
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PinnedIncidences (deg edges row column twice_multiplicity)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

noncomputable def frequent (A : Finset Plane) : Finset ℝ := spectrum A \ rareDistances A
noncomputable def few (A : Finset Plane) : Finset Plane :=
  A.filter (fun x => ∀ d ∈ frequent A, deg A x d ≤ 2)
noncomputable def centres (A : Finset Plane) : Finset Plane := A \ few A

theorem mem_centres {A : Finset Plane} {x : Plane} :
    x ∈ centres A ↔ x ∈ A ∧ ∃d ∈ frequent A, 3 ≤ deg A x d := by
  classical
  change x ∈ A \ A.filter _ ↔ _
  simp only [mem_sdiff, mem_filter]
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    by_contra! no
    exact hn ⟨hx, fun d hd => by have h := no d hd; omega⟩
  · rintro ⟨hx,d,hd,triple⟩
    exact ⟨hx, fun h => by have low := h.2 d hd; omega⟩

private theorem frequent_gt {A : Finset Plane} {d : ℝ} (hd : d ∈ frequent A) :
    A.card < pairMultiplicity A d := by
  classical
  obtain ⟨realized, notRare⟩ := mem_sdiff.mp hd
  obtain ⟨p,edge,eq⟩ := mem_image.mp realized
  have nonempty : (edges A d).Nonempty := ⟨p,mem_filter.mpr ⟨edge,eq⟩⟩
  have positive := card_pos.mpr nonempty
  rw [twice_multiplicity] at positive
  by_contra! small
  exact notRare (mem_filter.mpr ⟨mem_image.mpr ⟨p,edge,eq⟩,by omega,small⟩)

theorem frequent_degree_mass (A : Finset Plane) :
    2*((centres A).card+1)*(frequent A).card ≤ (centres A).card*(A.card-1) := by
  classical
  have lowSub : few A ⊆ A := filter_subset _ _
  have highSub : centres A ⊆ A := sdiff_subset
  have fSub : frequent A ⊆ spectrum A := sdiff_subset
  have cards : (centres A).card+(few A).card=A.card := by
    rw [show (centres A).card = A.card-(few A).card from card_sdiff_of_subset lowSub]
    exact Nat.sub_add_cancel (card_le_card lowSub)
  have height (d : ℝ) (hd : d ∈ frequent A) :
      2*((centres A).card+1) ≤ ∑x ∈ centres A, deg A x d := by
    have upper : (∑x ∈ few A,deg A x d) ≤ (few A).card*2 := calc
      _ ≤ ∑_x ∈ few A,2 := sum_le_sum (fun x hx => (mem_filter.mp hx).2 d hd)
      _ = _ := by simp
    have split : (∑x ∈ centres A,deg A x d)+(∑x ∈ few A,deg A x d) =
        ∑x ∈ A,deg A x d := sum_sdiff lowSub
    rw [column,twice_multiplicity] at split
    have popular := frequent_gt hd
    omega
  calc
    _ = ∑_d ∈ frequent A,2*((centres A).card+1) := by simp [Nat.mul_comm]
    _ ≤ ∑d ∈ frequent A,∑x ∈ centres A,deg A x d := sum_le_sum height
    _ = ∑x ∈ centres A,∑d ∈ frequent A,deg A x d := sum_comm
    _ ≤ ∑_x ∈ centres A,(A.card-1) := by
      apply sum_le_sum
      intro x hx
      rw [← row A (highSub hx)]
      exact sum_le_sum_of_subset_of_nonneg fSub (fun _ _ _ => Nat.zero_le _)
    _ = _ := by simp

theorem few_degree_mass (A : Finset Plane) :
    (few A).card*(A.card-1) ≤ (few A).card*(2*(frequent A).card) +
      2*A.card*(rareDistances A).card := by
  classical
  have lowSub : few A ⊆ A := filter_subset _ _
  have rSub : rareDistances A ⊆ spectrum A := filter_subset _ _
  have bounded (x : Plane) (hx : x ∈ few A) :
      (∑d ∈ frequent A,deg A x d) ≤ 2*(frequent A).card := calc
    _ ≤ ∑_d ∈ frequent A,2 := sum_le_sum (fun d hd => (mem_filter.mp hx).2 d hd)
    _ = _ := by simp [Nat.mul_comm]
  have ordinary (d : ℝ) (hd : d ∈ rareDistances A) :
      (∑x ∈ few A,deg A x d) ≤ 2*A.card := calc
    _ ≤ ∑x ∈ A,deg A x d :=
      sum_le_sum_of_subset_of_nonneg lowSub (fun _ _ _ => Nat.zero_le _)
    _ = 2*pairMultiplicity A d := (column A d).trans (twice_multiplicity A d)
    _ ≤ 2*A.card := Nat.mul_le_mul_left 2 (mem_filter.mp hd).2.2
  have popular : (∑x ∈ few A, ∑d ∈ frequent A,deg A x d) ≤
      (few A).card*(2*(frequent A).card) := calc
    _ ≤ ∑_x ∈ few A, (2*(frequent A).card) := sum_le_sum bounded
    _ = _ := by simp
  have rareCap : (∑x ∈ few A,∑d ∈ rareDistances A,deg A x d) ≤
      2*A.card*(rareDistances A).card := calc
    _ = ∑d ∈ rareDistances A,∑x ∈ few A,deg A x d := sum_comm
    _ ≤ ∑_d ∈ rareDistances A, (2*A.card) := sum_le_sum ordinary
    _ = _ := by simp [Nat.mul_comm]
  calc
    _ = ∑_x ∈ few A, (A.card-1) := by simp
    _ = ∑x ∈ few A, ∑d ∈ spectrum A,deg A x d :=
      sum_congr rfl (fun x hx => (row A (lowSub hx)).symm)
    _ = ∑x ∈ few A, ((∑d ∈ frequent A,deg A x d)+(∑d ∈ rareDistances A,deg A x d)) :=
      sum_congr rfl (fun x _ => (sum_sdiff rSub).symm)
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add popular rareCap

/-- If R is bounded, a positive proportion of the sites pin at least three
distinct neighbours at one globally frequent radius. -/
theorem cardinal (A : Finset Plane) :
    (A.card-(centres A).card)*(A.card-1) ≤
      2*A.card*(rareDistances A).card*((centres A).card+1) := by
  classical
  have lowSub : few A ⊆ A := filter_subset _ _
  have hcard : (centres A).card = A.card-(few A).card := card_sdiff_of_subset lowSub
  have sub := card_le_card lowSub
  have complement : A.card-(centres A).card = (few A).card := by omega
  rw [complement]
  have one := Nat.mul_le_mul_left (few A).card (frequent_degree_mass A)
  have two := Nat.mul_le_mul_right ((centres A).card+1) (few_degree_mass A)
  nlinarith only [one,two]

end Erdos132.FrequentTripleCentres
#print axioms Erdos132.FrequentTripleCentres.mem_centres
#print axioms Erdos132.FrequentTripleCentres.frequent_degree_mass
#print axioms Erdos132.FrequentTripleCentres.few_degree_mass
#print axioms Erdos132.FrequentTripleCentres.cardinal
