import RankBound
import IncreasingCharges

namespace Erdos132.LineOutliers
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

/-- Summing the outlier-pair charge over distinct distances improves the
quadratic error to a linear one. For t≥1, at least m+1-2t lengths are rare. -/
theorem rare_count_linear (A B : Finset Point) (sub : B ⊆ A)
    (hc : Collinear ℝ (B : Set Point)) (ht : 1 ≤ (A \ B).card) :
    B.card + 1 - 2*(A \ B).card ≤ (rareDistances A).card := by
  classical
  obtain he | hn := B.eq_empty_or_nonempty
  · subst B
    simp only [card_empty,zero_add] at *
    omega
  let O := A \ B
  let t := O.card
  obtain ⟨f,hf⟩ := Erdos132.CollinearRare.line_coordinate B hc
  have inj : Set.InjOn f (B : Set Point) := by
    intro x hx y hy eq
    apply dist_eq_zero.mp
    simp [hf x hx y hy, eq]
  obtain ⟨m,hm,hmin⟩ := B.exists_min_image f hn
  have dinj : Set.InjOn (dist m) (B : Set Point) := by
    intro a ha b hb h
    rw [hf m hm a ha, hf m hm b hb, abs_of_nonpos (sub_nonpos.mpr (hmin a ha)),
      abs_of_nonpos (sub_nonpos.mpr (hmin b hb))] at h
    exact inj ha hb (by linarith)
  let D := (B.erase m).filter (fun a => dist m a ∉ rareDistances A)
  have subD : D ⊆ B := (filter_subset _ _).trans (erase_subset _ _)
  have noM : m ∉ D := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  let w := fun a : Point => (edges O (dist m a)).card
  have charge (a : Point) (ha : a ∈ D) :
      2*((D.filter (fun x => f x < f a)).card + 2) ≤ 2*t + w a := by
    obtain ⟨haE,notrare⟩ := mem_filter.mp ha
    obtain ⟨hne,haB⟩ := mem_erase.mp haE
    have ea : (m,a) ∈ A.offDiag := mem_offDiag.mpr ⟨sub hm,sub haB,hne.symm⟩
    have re : dist m a ∈ A.offDiag.image (fun p => dist p.1 p.2) := mem_image.mpr ⟨(m,a),ea,rfl⟩
    have low : 1 < (edges A (dist m a)).card := by
      apply one_lt_card.mpr
      exact ⟨(m,a),mem_filter.mpr ⟨ea,rfl⟩,(a,m),
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub haB,sub hm,hne⟩,dist_comm a m⟩,
        fun eq => hne (congrArg Prod.snd eq)⟩
    have freq : A.card < (edges A (dist m a)).card / 2 := by
      by_contra! h
      have pos : 1 ≤ (edges A (dist m a)).card / 2 := by omega
      exact notrare (mem_filter.mpr ⟨re,pos,h⟩)
    have fma : f m < f a := (hmin a haB).lt_of_ne (fun eq => hne (inj hm haB eq).symm)
    have ssub : insert m (D.filter (fun x => f x < f a)) ⊆ B.filter (fun x => f x < f a) := by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact mem_filter.mpr ⟨hm,fma⟩
      · exact mem_filter.mpr ⟨subD (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have rank := card_le_card ssub
    rw [card_insert_of_notMem (fun h => noM (mem_filter.mp h).1)] at rank
    let upper := (B.filter (fun x => f a ≤ f x)).card
    let lower := (B.filter (fun x => f x < f a)).card
    change _ ≤ lower at rank
    have cutoff : upper + lower = B.card := by
      simpa using (B.card_filter_add_card_filter_not (fun x => f a ≤ f x))
    have core : (edges B (dist m a)).card ≤ 2*upper := rank_edges B f hf m a hm haB hmin
    have up := line_outlier_edges A B hc (dist m a)
    change _ ≤ (edges B (dist m a)).card + 4*t + w a at up
    have size : t + B.card = A.card := card_sdiff_add_card_eq_card sub
    omega
  have bound := increasing_charges D f (inj.mono subD) w t ht charge
  have ic := dinj.mono subD
  have all : ∑ a ∈ D, w a ≤ O.offDiag.card := calc
    _ = ∑ d ∈ D.image (dist m), (edges O d).card := by rw [sum_image ic]
    _ = (O.offDiag.filter (fun p => dist p.1 p.2 ∈ D.image (dist m))).card :=
      sum_card_fiberwise_eq_card_filter O.offDiag (D.image (dist m)) _
    _ ≤ _ := card_filter_le _ _
  have oo : O.offDiag.card = t*t-t := offDiag_card O
  have tpos : 1 ≤ t := ht
  have loss : D.card + 2 ≤ 2*t := by
    by_contra! bad
    have lo : t ≤ D.card+1-t := by omega
    have hi : t+1 ≤ D.card+2-t := by omega
    have prod := Nat.mul_le_mul lo hi
    have tsq : t ≤ t*t := by nlinarith
    have expand : t*(t+1)=t*t+t := by ring
    omega
  let G := (B.erase m) \ D
  have dg : D.card + G.card = B.card - 1 := by
    have eq := card_sdiff_add_card_eq_card (show D ⊆ B.erase m from filter_subset _ _)
    rw [card_erase_of_mem hm] at eq
    change D.card + ((B.erase m) \ D).card = _
    omega
  have good : G.card ≤ (rareDistances A).card := by
    apply card_le_card_of_injOn (dist m)
    · intro a ha
      obtain ⟨haE,hnD⟩ := mem_sdiff.mp ha
      by_contra h
      exact hnD (mem_filter.mpr ⟨haE,h⟩)
    · exact dinj.mono ((sdiff_subset.trans (erase_subset m B)) : G ⊆ B)
  change B.card + 1 - 2*t ≤ _
  omega

end Erdos132.LineOutliers

#print axioms Erdos132.LineOutliers.rare_count_linear
