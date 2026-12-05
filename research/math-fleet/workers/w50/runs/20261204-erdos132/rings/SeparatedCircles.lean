import CircleIncidence
import CollinearRare

namespace Erdos132.SeparatedCircles

open Erdos132.CircleIncidence Finset EuclideanGeometry
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical BigOperators

/-- A distance below the separation of the occupied radii stays on a single circle. -/
theorem partners (A : Finset Plane) (o : Plane) (H : Finset ℝ) (gap d : ℝ)
    (levels : ∀ x ∈ A, dist x o ∈ H)
    (apart : ∀ r ∈ H, ∀ s ∈ H, r ≠ s → gap ≤ |r-s|)
    (short : d < gap) {x : Plane} (hx : x ∈ A) :
    (A.filter fun y => dist y x = d).card ≤ 2 := by
  classical
  have same {y : Plane} (hy : y ∈ A) (len : dist y x = d) : dist y o = dist x o := by
    by_contra ne
    have big := apart _ (levels y hy) _ (levels x hx) ne
    have bound := abs_dist_sub_le y x o
    linarith
  by_cases center : x = o
  · have cover : (A.filter fun y => dist y x = d) ⊆ {o} := by
      intro y hy
      obtain ⟨ya,len⟩ := mem_filter.mp hy
      exact mem_singleton.mpr (dist_eq_zero.mp (by simpa only [center,dist_self] using same ya len))
    exact (card_le_card cover).trans (by simp)
  · let C : Sphere Plane := ⟨o,dist x o⟩
    let D : Sphere Plane := ⟨x,d⟩
    have ne : C ≠ D := fun h => center (congrArg Sphere.center h).symm
    apply le_trans _ (overlap_le_two A ne)
    apply card_le_card
    intro y hy
    obtain ⟨ya,len⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨ya,mem_sphere.mpr (same ya len)⟩,
      mem_filter.mpr ⟨ya,mem_sphere.mpr len⟩⟩

/-- Every realized distance below the radial gap is rare in the entire configuration. -/
theorem short_rare (A : Finset Plane) (d : ℝ)
    (degree : ∀ x ∈ A, (A.filter fun y => dist y x = d).card ≤ 2)
    (realized : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) :
    d ∈ rareDistances A := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have size : E.card ≤ 2*A.card := calc
    _ = ∑ x ∈ A, (E.filter fun p => p.2 = x).card :=
      card_eq_sum_card_fiberwise (f := Prod.snd)
        (fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).2.1)
    _ ≤ ∑ _ ∈ A, 2 := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (degree x hx)
      apply card_le_card_of_injOn Prod.fst
      · intro e he
        obtain ⟨edge,pin⟩ := mem_filter.mp he
        obtain ⟨pair,len⟩ := mem_filter.mp edge
        exact mem_filter.mpr ⟨(mem_offDiag.mp pair).1,by simpa only [← pin] using len⟩
      · intro e he f hf same
        exact Prod.ext same ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
    _ = _ := by simp [Nat.mul_comm]
  exact mem_filter.mpr ⟨realized,Erdos132.CollinearRare.realized_pos realized,Nat.div_le_of_le_mul size⟩

/-- One cluster of diameter below the radial gap contributes at least one rare
distance per two sites after its pin is removed. -/
theorem cluster (A S : Finset Plane) (o : Plane) (H : Finset ℝ) (gap : ℝ)
    (levels : ∀ x ∈ A, dist x o ∈ H)
    (apart : ∀ r ∈ H, ∀ s ∈ H, r ≠ s → gap ≤ |r-s|)
    (inside : S ⊆ A) (small : ∀ x ∈ S, ∀ y ∈ S, dist x y < gap) :
    S.card ≤ 2*(rareDistances A).card+1 := by
  classical
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨p,hp⟩ := h
  let T := S.erase p
  have reached (x : Plane) (hx : x ∈ T) : dist x p ∈ rareDistances A := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    apply short_rare A (dist x p) (fun y hy => partners A o H gap _ levels apart (small x mem p hp) (x := y) hy)
    exact mem_image.mpr ⟨(x,p),mem_offDiag.mpr ⟨inside mem,inside hp,ne⟩,rfl⟩
  have num : T.card ≤ (rareDistances A).card*2 := calc
    _ = ∑ d ∈ rareDistances A, (T.filter fun x => dist x p = d).card :=
      card_eq_sum_card_fiberwise reached
    _ ≤ ∑ _ ∈ rareDistances A, 2 := by
      apply sum_le_sum
      intro d _
      by_cases yes : (T.filter fun x => dist x p = d).Nonempty
      · obtain ⟨x,hx⟩ := yes
        obtain ⟨mem,len⟩ := mem_filter.mp hx
        have short : d < gap := len ▸ small x (mem_erase.mp mem).2 p hp
        apply le_trans _ (partners A o H gap d levels apart short (inside hp))
        apply card_le_card
        intro y hy
        obtain ⟨ym,yd⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨inside (mem_erase.mp ym).2,yd⟩
      · simp [not_nonempty_iff_eq_empty.mp yes]
    _ = _ := by simp
  change (S.erase p).card ≤ _ at num
  rw [card_erase_of_mem hp] at num
  omega

end Erdos132.SeparatedCircles

#print axioms Erdos132.SeparatedCircles.partners
#print axioms Erdos132.SeparatedCircles.short_rare
#print axioms Erdos132.SeparatedCircles.cluster
