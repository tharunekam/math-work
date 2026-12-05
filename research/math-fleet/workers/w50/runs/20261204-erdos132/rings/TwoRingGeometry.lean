import SeparatedCircles

namespace Erdos132.TwoRingGeometry

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.CircleIncidence (Plane)
open scoped Classical

noncomputable def spectrum (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun p => dist p.1 p.2)

noncomputable def cross (A B : Finset Plane) (d : ℝ) : Finset (Plane × Plane) :=
  (A ×ˢ B).filter fun p => dist p.1 p.2 = d

noncomputable def crossSpectrum (A B : Finset Plane) : Finset ℝ :=
  (A ×ˢ B).image fun p => dist p.1 p.2

/-- Each oriented outer-to-inner pair enters exactly one cross-distance count. -/
theorem cross_mass (A B : Finset Plane) :
    ∑ d ∈ crossSpectrum A B, (cross A B d).card = A.card*B.card := by
  calc
    _ = (A ×ˢ B).card := (card_eq_sum_card_image (fun p : Plane × Plane => dist p.1 p.2) _).symm
    _ = _ := by simp

/-- Without a chord of B at this length, each unordered edge of the union
is internal to A or joins A to B. This upper bound even allows intersections. -/
theorem multiplicity_le_outer_add_cross (A B : Finset Plane) (d : ℝ) (missing : d ∉ spectrum B) :
    pairMultiplicity (A ∪ B) d ≤ pairMultiplicity A d + (cross A B d).card := by
  classical
  let F (T : Finset Plane) := T.offDiag.filter (fun p => dist p.1 p.2 = d)
  let C := cross A B d
  have sub : F (A ∪ B) ⊆ F A ∪ (C ∪ C.image Prod.swap) := by
    rintro ⟨x,y⟩ h
    obtain ⟨pair,len⟩ := mem_filter.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
    rcases mem_union.mp hx with xa|xb
    · rcases mem_union.mp hy with ya|yb
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨xa,ya,ne⟩,len⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨xa,yb⟩,len⟩))
    · rcases mem_union.mp hy with ya|yb
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨ya,xb⟩,(dist_comm y x).trans len⟩,rfl⟩))
      · exact False.elim (missing (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨xb,yb,ne⟩,len⟩))
  have cs : (C.image Prod.swap).card = C.card := card_image_of_injective _ Prod.swap_injective
  have h₁ := card_le_card sub
  have h₂ := card_union_le (F A) (C ∪ C.image Prod.swap)
  have h₃ := card_union_le C (C.image Prod.swap)
  change (F (A∪B)).card/2 ≤ (F A).card/2+C.card
  omega

/-- Every distance, including an absent one, has multiplicity at most the
number of sites in a single circle. -/
theorem multiplicity_on_circle (A : Finset Plane) (o : Plane) (R d : ℝ)
    (circle : ∀ x ∈ A, dist x o = R) : pairMultiplicity A d ≤ A.card := by
  classical
  by_cases seen : d ∈ spectrum A
  · have degree (x : Plane) (hx : x ∈ A) : (A.filter fun y => dist y x = d).card ≤ 2 :=
      Erdos132.SeparatedCircles.partners A o {R} (d+1) d
        (fun y hy => mem_singleton.mpr (circle y hy))
        (by intro r hr s hs ne; exact False.elim (ne ((mem_singleton.mp hr).trans (mem_singleton.mp hs).symm)))
        (by linarith) hx
    exact (mem_filter.mp (Erdos132.SeparatedCircles.short_rare A d degree seen)).2.2
  · have empty : (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card = 0 := by
      by_contra! pos
      obtain ⟨p,h⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨off,len⟩ := mem_filter.mp h
      exact seen (mem_image.mpr ⟨p,off,len⟩)
    change (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card/2 ≤ A.card
    rw [empty]
    exact Nat.zero_le _

/-- Cross lengths absent from B are rare when each cross fiber has at most
|B| pairs and the vertices of A share a circle. -/
theorem cross_rare {A B : Finset Plane} (disjoint : Disjoint A B)
    (o : Plane) (R : ℝ) (circle : ∀ x ∈ A, dist x o = R)
    {d : ℝ} (found : d ∈ crossSpectrum A B) (missing : d ∉ spectrum B)
    (fiber : (cross A B d).card ≤ B.card) : d ∈ rareDistances (A ∪ B) := by
  classical
  obtain ⟨⟨x,y⟩,pair,len⟩ := mem_image.mp found
  obtain ⟨xa,yb⟩ := mem_product.mp pair
  have ne : x ≠ y := fun eq => disjoint_left.mp disjoint xa (by simpa only [eq] using yb)
  have realized : d ∈ spectrum (A ∪ B) := mem_image.mpr
    ⟨(x,y),mem_offDiag.mpr ⟨mem_union_left _ xa,mem_union_right _ yb,ne⟩,len⟩
  apply mem_filter.mpr
  refine ⟨realized,Erdos132.CollinearRare.realized_pos realized,?_⟩
  rw [card_union_of_disjoint disjoint]
  exact (multiplicity_le_outer_add_cross A B d missing).trans
    (Nat.add_le_add (multiplicity_on_circle A o R d circle) fiber)

/-- The cross spectrum can lose at most one candidate for each distinct
internal length of B. -/
theorem cross_spectrum_bound {A B : Finset Plane} (disjoint : Disjoint A B)
    (o : Plane) (R : ℝ) (circle : ∀ x ∈ A, dist x o = R)
    (fiber : ∀ d ∈ crossSpectrum A B, (cross A B d).card ≤ B.card) :
    (crossSpectrum A B).card ≤ (rareDistances (A ∪ B)).card + (spectrum B).card := by
  classical
  apply le_trans _ (card_union_le (rareDistances (A ∪ B)) (spectrum B))
  apply card_le_card
  intro d hd
  by_cases inside : d ∈ spectrum B
  · exact mem_union_right _ inside
  · exact mem_union_left _ (cross_rare disjoint o R circle hd inside (fiber d hd))

/-- A uniform cross-fiber cap gives the product lower bound in exactly
the numbers of physical sites, rare distances and inner distances. -/
theorem cross_mass_bound {A B : Finset Plane} (disjoint : Disjoint A B)
    (o : Plane) (R : ℝ) (circle : ∀ x ∈ A, dist x o = R)
    (cap : ℕ) (allowance : cap ≤ B.card)
    (fiber : ∀ d ∈ crossSpectrum A B, (cross A B d).card ≤ cap) :
    A.card*B.card ≤ cap*((rareDistances (A ∪ B)).card+(spectrum B).card) := by
  classical
  calc
    _ = ∑ d ∈ crossSpectrum A B, (cross A B d).card := (cross_mass A B).symm
    _ ≤ ∑ _d ∈ crossSpectrum A B, cap := sum_le_sum (fun d hd => fiber d hd)
    _ = cap*(crossSpectrum A B).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (cross_spectrum_bound disjoint o R circle
      (fun d hd => (fiber d hd).trans allowance))

end Erdos132.TwoRingGeometry
#print axioms Erdos132.TwoRingGeometry.cross_mass
#print axioms Erdos132.TwoRingGeometry.multiplicity_le_outer_add_cross
#print axioms Erdos132.TwoRingGeometry.multiplicity_on_circle
#print axioms Erdos132.TwoRingGeometry.cross_rare
#print axioms Erdos132.TwoRingGeometry.cross_spectrum_bound
#print axioms Erdos132.TwoRingGeometry.cross_mass_bound
