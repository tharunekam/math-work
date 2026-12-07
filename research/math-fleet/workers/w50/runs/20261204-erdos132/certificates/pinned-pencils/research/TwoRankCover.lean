import TwoPinnedRanks
import PencilRankBudget

namespace PinnedPencils.Linear

open Finset OMA.S_erdos_132
open scoped Classical

noncomputable section

/-- When the realized spectrum is short, the distances to two different pins already
bound the number of sites. -/
theorem two_pin_spectrum_bound {A : Finset Plane} {a b : Plane} (ha : a ∈ A)
    (hb : b ∈ A) (ne : a ≠ b) : A.card ≤ 2 + 2*(PinnedPencils.lengths A).card^2 := by
  have size : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨a,ha,b,hb,ne⟩
  have cut := OMA.R_erdos_132_R2.card_sub_two_le_two_mul_sq A size
  change A.card ≤ 2+2*(A.offDiag.image (fun p => dist p.1 p.2)).card^2
  omega

/-- Distinct frequent lengths persist amongst the highest R+2 distances when there are
at least R+2 distances in the first place. Both retain their exact realized rank. -/
theorem two_top_frequent {A : Finset Plane} {R : ℕ} (rdef : R=(rareDistances A).card)
    (enough : R+2 ≤ (PinnedPencils.lengths A).card) :
    ∃ e f : ℝ, e < f ∧ e∈top (R+2) (PinnedPencils.lengths A) ∧
      f∈top (R+2) (PinnedPencils.lengths A) ∧ A.card<pairMultiplicity A e ∧
      A.card<pairMultiplicity A f := by
  classical
  let V := top (R+2) (PinnedPencils.lengths A)
  have count : V.card=R+2 := (card_top _ _).trans (Nat.min_eq_left enough)
  have two : 1 < (V \ rareDistances A).card := by
    have cut := Finset.le_card_sdiff (rareDistances A) V
    rw [count,←rdef] at cut
    omega
  obtain ⟨d,hd,g,hg,ne⟩ := Finset.one_lt_card.mp two
  have frequent {v : ℝ} (hv : v∈V \ rareDistances A) : A.card<pairMultiplicity A v := by
    obtain ⟨topmem,outside⟩ := mem_sdiff.mp hv
    have active := (mem_top.mp topmem).1
    by_contra! small
    exact outside (mem_filter.mpr ⟨active,OMA.R_erdos_132_R2.multiplicity_pos active,small⟩)
  rcases lt_or_gt_of_ne ne with dg|gd
  · exact ⟨d,g,dg,(mem_sdiff.mp hd).1,(mem_sdiff.mp hg).1,frequent hd,frequent hg⟩
  · exact ⟨g,d,gd,(mem_sdiff.mp hg).1,(mem_sdiff.mp hd).1,frequent hg,frequent hd⟩

/-- For an arbitrary palette covering the diametral lens from its two centers, either
the whole spectrum is short or the sharp two-rank estimate holds. -/
theorem two_rank_cover {A : Finset Plane} {a b : Plane} {T : Finset ℝ}
    (ha : a∈A) (hb : b∈A) (ne : a≠b)
    (diam : ∀ x∈A, ∀ y∈A, dist x y ≤ dist a b)
    (cover : ∀ z∈A, dist a z∈T ∨ dist b z∈T) :
    A.card ≤ 2+2*((rareDistances A).card+1)^2 ∨
    A.card ≤ 4+8*T.card*((rareDistances A).card+2)*(4*(rareDistances A).card+3) := by
  classical
  let R := (rareDistances A).card
  let K := R+2
  by_cases enough : K ≤ (PinnedPencils.lengths A).card
  · right
    obtain ⟨e,f,lt,te,tf,fe,ff⟩ := two_top_frequent (R:=R) rfl enough
    let B := (extremes K A a b T ∪ extremes K A b a T) ∩ A
    have la : ∀ x∈A, dist b x ≤ dist a b := fun x hx => diam b hb x hx
    have lb : ∀ x∈A, dist a x ≤ dist b a := by
      intro x hx
      rw [dist_comm b a]
      exact diam a ha x hx
    have bsub : B ⊆ A := inter_subset_right
    have cap : B.card ≤ 4*T.card*K := by
      calc B.card ≤ (extremes K A a b T ∪ extremes K A b a T).card :=
             card_le_card inter_subset_left
           _ ≤ (extremes K A a b T).card + (extremes K A b a T).card := card_union_le _ _
           _ ≤ T.card*(2*K)+T.card*(2*K) := Nat.add_le_add (extremes_card K T la) (extremes_card K T lb)
           _ = 4*T.card*K := by ring
    have endpoints : ∀ x ∈ CentralStars.rest A a b, ∀ y ∈ CentralStars.rest A a b, x≠y →
        (dist x y=e ∨ dist x y=f) → x∈B := by
      intro x hx y hy _ edges
      obtain ⟨xb,xmid⟩ := mem_erase.mp hx
      obtain ⟨xa,xA⟩ := mem_erase.mp xmid
      obtain ⟨yb,ymid⟩ := mem_erase.mp hy
      obtain ⟨ya,yA⟩ := mem_erase.mp ymid
      have ranked : dist y x ∈ top K (PinnedPencils.lengths A) := by
        rw [dist_comm y x]
        rcases edges with h|h
        · simpa only [h] using te
        · simpa only [h] using tf
      apply mem_inter.mpr
      refine ⟨?_,xA⟩
      rcases cover x xA with h|h
      · exact mem_union_left _ (endpoint_of_noncentral la xA yA xa h ya ranked)
      · exact mem_union_right _ (endpoint_of_noncentral lb xA yA xb h yb ranked)
    have epos := OMA.R_erdos_132_R2.dist_pos_of_mem_image (mem_top.mp te).1
    have geom := TwoPinnedRanks.geometry ha hb ne diam bsub epos lt (mem_top.mp tf).1
      fe ff (mem_top.mp te).2 endpoints
    calc
      A.card ≤ 4+(8*R+6)*B.card := geom
      _ ≤ 4+(8*R+6)*(4*T.card*K) := Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
      _ = 4+8*T.card*(R+2)*(4*R+3) := by dsimp [K]; ring
  · left
    have small : (PinnedPencils.lengths A).card≤R+1 := by dsimp [K] at enough; omega
    calc
      A.card ≤ 2+2*(PinnedPencils.lengths A).card^2 := two_pin_spectrum_bound ha hb ne
      _ ≤ 2+2*(R+1)^2 := by gcongr

end
end PinnedPencils.Linear

#print axioms PinnedPencils.Linear.two_pin_spectrum_bound
#print axioms PinnedPencils.Linear.two_top_frequent
#print axioms PinnedPencils.Linear.two_rank_cover
