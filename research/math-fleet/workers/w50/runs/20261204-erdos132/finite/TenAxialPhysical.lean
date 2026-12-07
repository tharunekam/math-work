import TenAxialWordForms
import TwelveTriangularDeletion

namespace Erdos132.ElevenAxialCharts
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.TwelveTriangular (lengths TriangularFrame)
noncomputable section
open scoped Classical

/-- A site numbering and a bijection from the five hues onto the actual
distances, preserving the length of every off-diagonal edge. -/
def Encodes (A : Finset Plane) (n word : Nat) : Prop :=
  ∃ p : Fin n ≃ A, ∃ d : Hue ≃ lengths A, ∀ i j, i≠j →
    dist (p i).val (p j).val=(d (hue word i j)).val

theorem geometric_frame {A : Finset Plane} {n word : Nat} (encoded : Encodes A n word)
    (frame : ∀ r : Configuration n word, Framed r) : TriangularFrame A := by
  classical
  obtain ⟨p,d,edges⟩ := encoded
  let r : Configuration n word := {
    point := fun i => (p i).val
    value := fun h => (d h).val^2
    injective := Subtype.val_injective.comp p.injective
    edge := fun i j ne => congrArg (fun z : ℝ => z^2) (edges i j ne)
  }
  obtain ⟨a,b,c,L,positive,ab,ac,bc,levels⟩ := frame r
  refine ⟨(p a).val,(p a).property,(p b).val,(p b).property,(p c).val,(p c).property,
    L,positive,ab,ac,bc,?_⟩
  intro x hx y hy
  by_cases same : x=y
  · subst y
    refine ⟨0,?_⟩
    rw [show Erdos132.TwelveTriangular.palette 0=0 by decide,Int.cast_zero,mul_zero,
      Erdos132.TwelveTriangular.Metric.self]
  · have measured : dist x y∈lengths A :=
      mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,same⟩,rfl⟩
    let h := d.symm ⟨dist x y,measured⟩
    have eq := congrArg Subtype.val (d.apply_symm_apply ⟨dist x y,measured⟩)
    change (d h).val=dist x y at eq
    obtain ⟨k,hk⟩ := levels h
    exact ⟨k,(congrArg (fun z : ℝ => z^2) eq.symm).trans hk⟩

/-- The same normalized equilateral frame and the five allowed lengths work
in any superset which introduces no additional distance. -/
theorem extend_frame {A B : Finset Plane} (sub : B⊆A)
    (noNew : (lengths A).card ≤ (lengths B).card) (frame : TriangularFrame B) :
    TriangularFrame A := by
  obtain ⟨o,ho,b,hb,c,hc,L,pos,ob,oc,bc,pal⟩ := frame
  exact ⟨o,sub ho,b,sub hb,c,sub hc,L,pos,ob,oc,bc,
    Erdos132.TwelveTriangular.inherit_palette sub noNew pal⟩

theorem frame_of_ten_subset {A B : Finset Plane} (sub : B⊆A)
    (noNew : (lengths A).card≤(lengths B).card) {word : Nat}
    (listed : word∈tenTriangularWords) (encoded : Encodes B 10 word) : TriangularFrame A :=
  extend_frame sub noNew (geometric_frame encoded (frame_of_ten_word word listed))

end
end Erdos132.ElevenAxialCharts

#print axioms Erdos132.ElevenAxialCharts.frame_of_ten_subset
