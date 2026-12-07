import NineClassifiedDistances

namespace Erdos132.TenRareBudget
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

noncomputable abbrev spectrum := NineTenReduction.spectrum

/-- With two rare distances on ten sites, all the remaining lengths have
at least eleven unordered pairs. The two rare frequencies sum to at most
twelve, so one has at most six pairs. -/
theorem budget (classify : TenDeletionGeometry.NineClassification)
    (A : Finset Plane) (size : A.card=10) (bad : (rareDistances A).card<3) :
    (spectrum A).card=5 ∧ (rareDistances A).card=2 ∧
    ((spectrum A)\rareDistances A).card=3 ∧
    (∀ d ∈ (spectrum A)\rareDistances A,11≤pairMultiplicity A d) ∧
    (∑ d∈rareDistances A,pairMultiplicity A d)≤12 ∧
    ∃ d∈rareDistances A,pairMultiplicity A d≤6 := by
  classical
  let D := spectrum A
  let R := rareDistances A
  let F := D\R
  have baseline := NineClassifiedDistances.ten classify A size
  change 5≤D.card ∧ 2≤R.card at baseline
  change R.card<3 at bad
  have cr : R.card=2 := by omega
  have sub : R⊆D := fun _ h => (mem_filter.mp h).1
  have cardF : F.card=D.card-R.card := card_sdiff_of_subset sub
  have big (d : ℝ) (hd : d∈F) : 11≤pairMultiplicity A d := by
    obtain ⟨mem,missing⟩ := mem_sdiff.mp hd
    by_contra! small
    exact missing (mem_filter.mpr ⟨mem,CollinearRare.realized_pos mem,by omega⟩)
  have one (d : ℝ) (hd : d∈R) : 1≤pairMultiplicity A d :=
    CollinearRare.realized_pos (sub hd)
  have sumBig : 11*F.card≤∑ d∈F,pairMultiplicity A d := by
    calc
      11*F.card=∑ _d∈F,11 := by simp [Nat.mul_comm]
      _≤_ := sum_le_sum big
  have sumSmall : 2≤∑ d∈R,pairMultiplicity A d := by
    calc
      2=∑ _d∈R,1 := by simp [cr]
      _≤_ := sum_le_sum one
  let arcs (d : ℝ) := (A.offDiag.filter (fun p => dist p.1 p.2=d)).card
  have allArcs : (∑d∈D,arcs d)=90 := by
    calc
      _=A.offDiag.card := by
        symm
        apply card_eq_sum_card_fiberwise
        exact fun p hp => mem_image_of_mem _ hp
      _=90 := by rw [offDiag_card,size]
  have allPairs : 2*(∑d∈D,pairMultiplicity A d)≤90 := by
    rw [Finset.mul_sum,←allArcs]
    apply sum_le_sum
    intro d _
    change 2*(arcs d/2)≤arcs d
    omega
  have split : (∑d∈F,pairMultiplicity A d)+(∑d∈R,pairMultiplicity A d)
      =∑d∈D,pairMultiplicity A d := sum_sdiff sub
  have cf : F.card=3 := by omega
  have cd : D.card=5 := by omega
  have cap : (∑d∈R,pairMultiplicity A d)≤12 := by omega
  refine ⟨cd,cr,cf,big,cap,?_⟩
  by_contra! larger
  have tooMany : 14≤∑d∈R,pairMultiplicity A d := by
    calc
      14=∑_d∈R,7 := by simp [cr]
      _≤_ := sum_le_sum (fun d hd => by have h := larger d hd; omega)
  omega

/-- Each vertex deletion must demote at least one globally frequent length.
The global and deleted multiplicities are for the very same real distance. -/
theorem deletion (nine : ∀B : Finset Plane,B.card=9 → 3≤(rareDistances B).card)
    (A : Finset Plane) (size : A.card=10) (bad : (rareDistances A).card<3)
    {x : Plane} (hx : x∈A) :
    ∃d∈rareDistances (A.erase x),d∈spectrum A\rareDistances A ∧
      11≤pairMultiplicity A d ∧ pairMultiplicity (A.erase x) d≤9 := by
  classical
  have eraseSize : (A.erase x).card=9 := by rw [card_erase_of_mem hx,size]
  have after := nine (A.erase x) eraseSize
  have newColour : ¬rareDistances (A.erase x)⊆rareDistances A := by
    intro subset
    have := card_le_card subset
    omega
  obtain ⟨d,afterMem,beforeMiss⟩ := Finset.not_subset.mp newColour
  have hz := mem_filter.mp afterMem
  have beforeMem := NineTenReduction.spectrum_mono (erase_subset x A) hz.1
  have many : 11≤pairMultiplicity A d := by
    by_contra! tooSmall
    exact beforeMiss (mem_filter.mpr ⟨beforeMem,CollinearRare.realized_pos beforeMem,by omega⟩)
  exact ⟨d,afterMem,mem_sdiff.mpr ⟨beforeMem,beforeMiss⟩,many,by simpa only [eraseSize] using hz.2.2⟩

end Erdos132.TenRareBudget
#print axioms Erdos132.TenRareBudget.budget
#print axioms Erdos132.TenRareBudget.deletion
