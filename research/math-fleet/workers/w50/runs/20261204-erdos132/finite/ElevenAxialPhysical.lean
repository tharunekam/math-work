import ElevenAxialWordForms
import TwelveCappedCatalogue
import TwelveTriangularDeletion

namespace Erdos132.ElevenAxialCharts
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.TwelveTriangular (lengths RegularRows TriangularFrame)
open Erdos132.ElevenCappedCatalogue (Covered colour degree regular_degrees)
noncomputable section
open scoped Classical

private theorem hue_lt {i j : Vertex} (h : i<j) (w : Nat) : hue w i j=colour w i j := by
  apply Fin.ext
  have le : i.val≤j.val := Nat.le_of_lt h
  simp [hue,colour,min_eq_left le,max_eq_right le]

private theorem hue_comm (w : Nat) (i j : Vertex) : hue w i j=hue w j i := by
  simp only [hue,min_comm i.val j.val,max_comm i.val j.val]

/-- A covered five-distance configuration either has two neighbours of
each colour at every site or carries the full physical triangular frame. -/
theorem types_of_covered (B : Finset Plane) (covered : Covered B) :
    RegularRows B ∨ TriangularFrame B := by
  classical
  obtain ⟨w,listed,p,d,edges⟩ := covered
  let value : Hue → ℝ := fun h => (d h).val^2
  have point_inj : Function.Injective (fun i => (p i).val) := Subtype.val_injective.comp p.injective
  have pos (h : Hue) : 0<(d h).val := by
    obtain ⟨⟨a,b⟩,he,eq⟩ := mem_image.mp (d h).property
    exact eq ▸ dist_pos.mpr (mem_offDiag.mp he).2.2
  have val_inj : Function.Injective value := by
    intro h k eq
    apply d.injective
    apply Subtype.ext
    exact (sq_eq_sq₀ (pos h).le (pos k).le).mp eq
  have sq (i j : Vertex) (lt : i<j) :
      sqDist (p i).val (p j).val=value (colour w i j) :=
    congrArg (fun z : ℝ => z^2) (edges i j lt)
  let r : Realization w := {
    point := fun i => (p i).val
    value := value
    injective := point_inj
    edge := by
      intro i j ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · rw [hue_lt lt]
        exact sq i j lt
      · rw [hue_comm w i j,hue_lt gt,Erdos132.TwelveTriangular.Metric.flip (p i).val (p j).val]
        exact sq j i gt
  }
  rcases word_types listed r with regular | framed
  · left
    intro z hz t ht
    let i := p.symm ⟨z,hz⟩
    let h := d.symm ⟨t,ht⟩
    have zi : (p i).val=z := congrArg Subtype.val (p.apply_symm_apply ⟨z,hz⟩)
    have ht' : (d h).val=t := congrArg Subtype.val (d.apply_symm_apply ⟨t,ht⟩)
    rw [←zi,←ht']
    have count := Erdos132.PatternMultiplicity.row_count B p (colour w) value val_inj sq
      i (pos h) (rfl : (d h).val^2=value h)
    apply count.trans
    change degree w i h=2
    rw [regular]
    exact regular_degrees i h
  · right
    obtain ⟨a,b,c,L,positive,ab,ac,bc,levels⟩ := framed
    refine ⟨(p a).val,(p a).property,(p b).val,(p b).property,(p c).val,(p c).property,
      L,positive,ab,ac,bc,?_⟩
    intro x hx y hy
    by_cases same : x=y
    · subst y
      refine ⟨0,?_⟩
      rw [show Erdos132.TwelveTriangular.palette 0=0 by decide,Int.cast_zero,mul_zero,
        Erdos132.TwelveTriangular.Metric.self]
    · have measured : dist x y∈lengths B :=
        mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,same⟩,rfl⟩
      let h := d.symm ⟨dist x y,measured⟩
      have eq := congrArg Subtype.val (d.apply_symm_apply ⟨dist x y,measured⟩)
      change (d h).val=dist x y at eq
      obtain ⟨k,hk⟩ := levels h
      exact ⟨k,(congrArg (fun z : ℝ => z^2) eq.symm).trans hk⟩

end
end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.types_of_covered
