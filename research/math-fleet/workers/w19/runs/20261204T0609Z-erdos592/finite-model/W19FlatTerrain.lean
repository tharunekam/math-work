/- SPDX-License-Identifier: Apache-2.0
Unbounded flat-right triangle for left terrain with successive 1,2,3,d,1
witnesses and arbitrary bounded intervening subwords.
-/
import W19FlatFiveTriangle
namespace W19FlatTerrain
open W19AlignedPhysicalTrees W19FlatFiveOwners W19FlatFiveTriangle W19ExactChoices W19ExactWord W19GapSchedule
  W19PrefixGraft W19LeafTape W19HeardPivot W19SharedLeafSpan

private theorem part (l : List Height) (h : Height) (r : List Height)
    (low : ∀ a∈l++h::r,val a≤val h) :
    ∃ p : Part,p.all=l++h::r ∧ p.maximum=val h := by
  have has : ∃ pre w,pre++[w]=l++h::r := by
    cases l with
    | nil => exact splitLast h r
    | cons a t => exact splitLast a (t++h::r)
  obtain ⟨pre,w,e⟩ := has
  refine ⟨⟨pre,w⟩,e,?_⟩
  change max (peak 0 pre) (val w)=val h
  rw [endPeak,e]
  exact peakAppendPivot l h r low

def terrain (L M N T : List Height) (d : Height) :=
  (Height.one::(L++ .two::(M++ .three::(N++d::(T++[.one])))))

theorem certificate (L M N T : List Height) (d : Height)
    (l1 : ∀ a∈L,val a≤1) (m2 : ∀ a∈M,val a≤2) (nd : ∀ a∈N,val a≤val d) (td : ∀ a∈T,val a≤val d) :
    Certified ((terrain L M N T d).map val) (List.replicate ((terrain L M N T d).length-1) 1) := by
  have oneMin : 1≤val d := by cases d <;> decide
  have boundedP : ∀ a∈[]++Height.one::L,val a≤val .one := by
    simp only [List.nil_append,List.mem_cons]
    intro a h;rcases h with rfl|e
    · exact le_rfl
    · exact l1 a e
  have boundedQ : ∀ a∈L++Height.two::M,val a≤val .two := by
    intro a h;rcases List.mem_append.mp h with e|e
    · have := l1 a e;change val a≤2;omega
    · rcases List.mem_cons.mp e with rfl|e
      · exact le_rfl
      · exact m2 a e
  have boundedS : ∀ a∈N++d::(T++[.one]),val a≤val d := by
    intro a h;rcases List.mem_append.mp h with e|e
    · exact nd _ e
    · rcases List.mem_cons.mp e with rfl|e
      · exact le_rfl
      · rcases List.mem_append.mp e with t|u
        · exact td _ t
        · obtain rfl := List.mem_singleton.mp u;exact oneMin
  obtain ⟨p,pa,pm⟩ := part [] .one L boundedP
  obtain ⟨q,qa,qm⟩ := part L .two M boundedQ
  obtain ⟨r,ra,rm⟩ := part M .three N (fun a _ => by cases a <;> decide)
  obtain ⟨s,sa,sm⟩ := part N d (T++[.one]) boundedS
  obtain ⟨early,w,ew⟩ := splitLast .one (L++ .two::(M++ .three::(N++d::T)))
  have last : early.map val++[val w,1]=(terrain L M N T d).map val := by
    have raw := congrArg (fun x : List Height => (x++[Height.one]).map val) ew
    simpa [terrain,List.append_assoc,val] using raw
  have first : firstView p q r s (T++[.one])=(terrain L M N T d).map val := by
    simp [firstView,pa,qm,ra,sm,terrain,List.append_assoc]
  have second : secondView p q r s=(terrain L M N T d).map val := by
    simp [secondView,pm,qa,rm,sa,terrain,List.append_assoc]
  simpa using W19FlatFiveTriangle.certificate p q r s (T++[.one]) early w _ first second last

theorem triangle (g : Family) (L M N T : List Height) (d : Height)
    (l1 : ∀ a∈L,val a≤1) (m2 : ∀ a∈M,val a≤2) (nd : ∀ a∈N,val a≤val d) (td : ∀ a∈T,val a≤val d)
    (hl : g.leftRecord=architectRecord (true,(terrain L M N T d).map val))
    (hr : g.rightRecord=architectRecord (true,List.replicate ((terrain L M N T d).length-1) 1))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨a,b,c,ks,aa,ab,ba,bb,ca,cb,o⟩ := certificate L M N T d l1 m2 nd td
  exact W19GapSchedule.triangle g a b c _ _ _ hl hr aa ab ba bb ca cb o floor win
end W19FlatTerrain
