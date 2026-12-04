/- SPDX-License-Identifier: Apache-2.0
All ternary flat-right records in the hard two-sided regime measured at
the first three have a genuine unbounded physical triangle certificate.
-/
import W19FlatTerrain
namespace W19FlatHardShape
open W19AlignedPhysicalTrees W19FlatTerrain W19PrefixGraft W19ExactChoices W19ExactWord W19GapSchedule

def shape (U V : List Height) := Height.one::(U++ .three::(V++[.one]))

theorem certificate (U V : List Height) (before : Height.three∉U) (middle : Height.two∈U)
    (afterward : Height.two∈V ∨ Height.three∈V) :
    Certified ((shape U V).map val) (List.replicate ((shape U V).length-1) 1) := by
  obtain ⟨L,M,split,noTwo⟩ := List.eq_append_cons_of_mem middle
  have m2 (t : Height) (ht : t∈M) : val t≤2 := by
    cases t with
    | one => decide
    | two => decide
    | three => exact (before (by simp [split,ht])).elim
  have l1 (t : Height) (ht : t∈L) : val t≤1 := by
    cases t with
    | one => decide
    | two => exact (noTwo ht).elim
    | three => exact (before (by simp [split,ht])).elim
  have maxV : ∃ d∈V,∀ t∈V,val t≤val d := by
    by_cases top : Height.three∈V
    · exact ⟨.three,top,fun t _ => by cases t <;> decide⟩
    · refine ⟨.two,afterward.resolve_right top,?_⟩
      intro t ht
      cases t with
      | one => decide
      | two => decide
      | three => exact (top ht).elim
  obtain ⟨d,mem,bound⟩ := maxV
  obtain ⟨N,T,vEq⟩ := List.append_of_mem mem
  have nd (t : Height) (ht : t∈N) := bound t (by rw [vEq];exact List.mem_append_left _ ht)
  have td (t : Height) (ht : t∈T) := bound t (by simp [vEq,ht])
  have eq : shape U V=terrain L M N T d := by simp [shape,terrain,split,vEq,List.append_assoc]
  rw [eq]
  exact W19FlatTerrain.certificate L M N T d l1 m2 nd td

theorem triangle (g : Family) (U V : List Height) (before : Height.three∉U) (middle : Height.two∈U)
    (afterward : Height.two∈V ∨ Height.three∈V)
    (hl : g.leftRecord=architectRecord (true,(shape U V).map val))
    (hr : g.rightRecord=architectRecord (true,List.replicate ((shape U V).length-1) 1))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨a,b,c,ks,aa,ab,ba,bb,ca,cb,o⟩ := certificate U V before middle afterward
  exact W19GapSchedule.triangle g a b c _ _ _ hl hr aa ab ba bb ca cb o floor win
end W19FlatHardShape
