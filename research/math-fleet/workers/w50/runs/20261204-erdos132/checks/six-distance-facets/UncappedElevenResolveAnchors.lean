import CanonicalElevenRegular
import CircleFibers

namespace Erdos132.UncappedEleven
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.EndpointDeletions (regularImage complexChart complexChart_dist)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

private theorem few_of_short {A : Finset Plane} (size : A.card=11)
    (short : (rareDistances A).card<2) : (spectrum A).card≤5 := by
  classical
  let H:=spectrum A\rareDistances A
  have sub : rareDistances A⊆spectrum A:=filter_subset _ _
  have partition:=card_sdiff_add_card_eq_card sub
  have each (d : ℝ) (hd : d∈H) : 12≤pairMultiplicity A d := by
    obtain ⟨seen,absent⟩:=mem_sdiff.mp hd
    by_contra low
    exact absent (mem_filter.mpr ⟨seen,Erdos132.CollinearRare.realized_pos seen,by omega⟩)
  have cover : H⊆spectrum A:=sdiff_subset
  have cost : H.card*12≤∑ d∈spectrum A,pairMultiplicity A d := calc
    _ = ∑ _d∈H,(12:Nat) := by simp
    _ ≤ ∑ d∈H,pairMultiplicity A d := sum_le_sum each
    _ ≤ _ := sum_le_sum_of_subset cover
  have total:=Erdos132.ThirteenFrequency.total A
  rw [size] at total
  change H.card+(rareDistances A).card=(spectrum A).card at partition
  omega

private theorem regular_counts (A : Finset Plane) (size : A.card=11) (shape : regularImage 11 A) :
    rareDistances A=spectrum A := by
  classical
  obtain ⟨c,w,eq⟩:=shape
  let Z:=A.map complexChart
  have count : Z.card=11 := by simp [Z,size]
  obtain ⟨a,member⟩:=card_pos.mp (show 0<Z.card by omega)
  let R:=dist a c
  have power (z : ℂ) (mem : z∈Z) : (z-c)^11=w := by
    have h : z∈Erdos132.RegularDeletion.powerFibre 11 c w := eq ▸ mem
    exact h
  have circle (z : ℂ) (mem : z∈Z) : dist z c=R := by
    change dist z c=dist a c
    rw [dist_eq_norm,dist_eq_norm]
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 11≠0)).mp
    simpa only [Complex.norm_pow] using congrArg norm ((power z mem).trans (power a member).symm)
  have radius : R≠0 := by
    intro zero
    have sub : Z⊆{c} := by
      intro z hz
      exact mem_singleton.mpr (dist_eq_zero.mp ((circle z hz).trans zero))
    have small:=card_le_card sub
    rw [card_singleton,count] at small
    omega
  apply Subset.antisymm (filter_subset _ _)
  intro d seen
  let E:=A.offDiag.filter (fun t=>dist t.1 t.2=d)
  have proj : (↑E : Set (Plane × Plane)).MapsTo Prod.fst A := by
    intro p hp
    exact (mem_offDiag.mp (mem_filter.mp hp).1).1
  have two (x : Plane) (hx : x∈A) : (E.filter (fun p=>p.1=x)).card≤2 := by
    have off : c≠complexChart x := by
      intro zero
      have radial:=circle (complexChart x) (mem_map_of_mem complexChart hx)
      rw [←zero,dist_self] at radial
      exact radius radial.symm
    apply le_trans _ (Erdos132.CircleFibers.circle_fiber_le_two Z off circle d)
    apply card_le_card_of_injOn (fun p=>complexChart p.2)
    · intro p hp
      obtain ⟨present,left⟩:=mem_filter.mp hp
      obtain ⟨inA,measured⟩:=mem_filter.mp present
      refine mem_filter.mpr ⟨mem_map_of_mem complexChart (mem_offDiag.mp inA).2.1,?_⟩
      rw [complexChart_dist,←left,dist_comm]
      exact measured
    · intro p hp q hq same
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (complexChart.injective same)
  have upper : E.card≤A.card*2 := calc
    _ = ∑ x∈A,(E.filter (fun p=>p.1=x)).card := card_eq_sum_card_fiberwise proj
    _ ≤ ∑ _x∈A,(2:Nat) := sum_le_sum two
    _ = _ := by simp
  have exactCount : 2*pairMultiplicity A d=E.card:=Erdos132.ThirteenFrequency.twice_frequency A d
  exact mem_filter.mpr ⟨seen,Erdos132.CollinearRare.realized_pos seen,by omega⟩

/-- A complete six- and seven-pin certificate suffices for the unrestricted
canonical eleven-point statement. The dense case has an eleven-gon whose
chord frequencies are bounded by the two possible partners at every site. -/
theorem resolve_anchors (A : Finset Plane) (size : A.card=11)
    (case7 : (spectrum A).card≤5 → ∀B⊆A,B.card=7 → (spectrum B).card≤4 → 2≤(rareDistances A).card)
    (case6 : (spectrum A).card≤5 → (∀C⊆A,C.card=7 → 5≤(spectrum C).card) →
      ∀B⊆A,B.card=6 → (spectrum B).card≤4 → 2≤(rareDistances A).card) : 2≤(rareDistances A).card := by
  classical
  by_contra short
  have small:=few_of_short size (by omega)
  have dense7 (B : Finset Plane) (sub : B⊆A) (nr : B.card=7) : 5≤(spectrum B).card := by
    by_contra low
    exact short (case7 small B sub nr (by omega))
  have dense6 (B : Finset Plane) (sub : B⊆A) (nr : B.card=6) : 5≤(spectrum B).card := by
    by_contra low
    exact short (case6 small dense7 B sub nr (by omega))
  obtain ⟨B,sub,nr⟩:=exists_subset_card_eq (s:=A) (show 6≤A.card by omega)
  have included : spectrum B⊆spectrum A := by
    intro d hd
    obtain ⟨⟨x,y⟩,edge,eq⟩:=mem_image.mp hd
    obtain ⟨hx,hy,xy⟩:=mem_offDiag.mp edge
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,xy⟩,eq⟩
  have five : (spectrum A).card=5:=Nat.le_antisymm small ((dense6 B sub nr).trans (card_le_card included))
  have regular:=Erdos132.ElevenRegular.regular_of_no_sparse_six A size five dense6
  rw [regular_counts A size regular,five] at short
  omega
end Erdos132.UncappedEleven
#print axioms Erdos132.UncappedEleven.resolve_anchors
