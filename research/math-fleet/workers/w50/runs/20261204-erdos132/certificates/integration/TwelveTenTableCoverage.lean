import TwelveTenWordCoverage
import PaletteEncoding

namespace Erdos132.TenPhysicalProfile
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ElevenAxialCharts (Hue hue)
open Erdos132.PatternRestriction (Colouring Realizable Embedding label)
open Erdos132.TwelveTriangular (lengths)
open OMA.S_erdos_132 (rareDistances)
noncomputable section
open scoped Classical

/-- Every realizable fully used five-colour table on ten sites contains a
relabelling of one of the nineteen supplied tables. Both map sizes agree. -/
def TenTableCoverage : Prop :=
  ∀ c : Colouring 10 5, Realizable c →
    (∀ h, ∃ i j, i≠j ∧ label c i j=h) →
    ∃ w∈allWords, Nonempty (Embedding (hue w) c)

private theorem sorted_hue {n : Nat} (w : Nat) (i j : Fin n) :
    label (hue w) i j=hue w i j := by
  rcases le_total i j with h|h
  · simp only [label,min_eq_left h,max_eq_right h]
  · rw [label,min_eq_right h,max_eq_left h]
    simp only [hue,min_comm j.val i.val,max_comm j.val i.val]

theorem word_coverage_of_tables (classify : TenTableCoverage) : TenWordCoverage := by
  classical
  intro A size five
  let p : Fin 10 ≃ A := (Finset.equivFinOfCardEq size).symm
  let d : Hue ≃ lengths A := (Finset.equivFinOfCardEq five).symm
  have pinj : Function.Injective (fun i => (p i).val) := Subtype.val_injective.comp p.injective
  have measured (i j : Fin 10) (ne : i≠j) : dist (p i).val (p j).val∈lengths A :=
    mem_image.mpr ⟨((p i).val,(p j).val),mem_offDiag.mpr
      ⟨(p i).property,(p j).property,pinj.ne ne⟩,rfl⟩
  let c : Colouring 10 5 := fun i j =>
    if ne : i≠j then d.symm ⟨_,measured i j ne⟩ else 0
  have edge (i j : Fin 10) (ne : i≠j) : dist (p i).val (p j).val=(d (c i j)).val := by
    simp only [c,dif_pos ne,Equiv.apply_symm_apply]
  have ordered (i j : Fin 10) (ne : i≠j) : dist (p i).val (p j).val=(d (label c i j)).val := by
    rcases lt_or_gt_of_ne ne with h|h
    · simpa only [label,min_eq_left h.le,max_eq_right h.le] using edge i j ne
    · simpa only [label,min_eq_right h.le,max_eq_left h.le] using
        (dist_comm (p i).val (p j).val).trans (edge j i ne.symm)
  have positive (h : Hue) : 0<(d h).val := by
    obtain ⟨⟨x,y⟩,he,eq⟩ := mem_image.mp (d h).property
    exact eq ▸ dist_pos.mpr (mem_offDiag.mp he).2.2
  have actual : Realizable c := by
    refine ⟨fun i => (p i).val,fun h => (d h).val^2,pinj,?_,?_⟩
    · intro h k same
      exact d.injective (Subtype.ext ((sq_eq_sq₀ (positive h).le (positive k).le).mp same))
    · intro i j lt
      exact congrArg (fun z : ℝ => z^2) (edge i j lt.ne)
  have allHues (h : Hue) : ∃ i j, i≠j ∧ label c i j=h := by
    obtain ⟨⟨x,y⟩,he,eq⟩ := mem_image.mp (d h).property
    obtain ⟨hx,hy,xy⟩ := mem_offDiag.mp he
    let i := p.symm ⟨x,hx⟩
    let j := p.symm ⟨y,hy⟩
    have xi : (p i).val=x := congrArg Subtype.val (p.apply_symm_apply ⟨x,hx⟩)
    have yj : (p j).val=y := congrArg Subtype.val (p.apply_symm_apply ⟨y,hy⟩)
    have ne : i≠j := fun h => xy (xi.symm.trans ((congrArg (fun k => (p k).val) h).trans yj))
    refine ⟨i,j,ne,d.injective (Subtype.ext ?_)⟩
    calc
      _ = dist (p i).val (p j).val := (ordered i j ne).symm
      _ = (d h).val := by simpa only [xi,yj] using eq
  obtain ⟨w,hw,⟨e⟩⟩ := classify c actual allHues
  let v := Equiv.ofBijective e.site (Finite.injective_iff_bijective.mp e.site.injective)
  let u := Equiv.ofBijective e.colour (Finite.injective_iff_bijective.mp e.colour.injective)
  refine ⟨w,hw,v.trans p,u.trans d,?_⟩
  intro i j ne
  change dist (p (e.site i)).val (p (e.site j)).val=(d (e.colour (hue w i j))).val
  rw [ordered _ _ (e.site.injective.ne ne),e.edges i j ne,sorted_hue]

theorem twelve_of_ten_tables (classify : TenTableCoverage) (A : Finset Plane) (size : A.card=12) :
    2≤(rareDistances A).card :=
  twelve_of_ten_word_coverage (word_coverage_of_tables classify) A size

end
end Erdos132.TenPhysicalProfile

#print axioms Erdos132.TenPhysicalProfile.twelve_of_ten_tables
