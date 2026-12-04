/- SPDX-License-Identifier: Apache-2.0
A flat-two counterexample must start at one and pass through a two before
its first three. All other finite left words give the fixed-record triangle.
-/
import W19FinishTailTriangle
import W19MaximumBarrier
import W19AnalyticCover
namespace W19FlatTwoBarrier
open W19AlignedPhysicalTrees W19GapSchedule W19PrefixGraft W19ExactChoices W19ExactWord

private theorem belowTwo {xs : List Height} (no : Height.three∉xs) : ∀ h∈xs,val h≤2 := by
  intro h hh
  cases h <;> first | decide | exact (no hh).elim

theorem firstPeak (u : Height) (U S : List Height) (low : ∀ t∈U,val t≤val u) :
    Certified ((u::(U++Height.three::S)).map val) (List.replicate (U.length+1+S.length) 2) := by
  let X := u::(U++Height.three::S)
  have mem : Height.three∈X.reverse := by simp [X]
  obtain ⟨T,P,e,no⟩ := List.eq_append_cons_of_mem mem
  have eq : P.reverse++Height.three::T.reverse=X := by
    simpa [List.append_assoc] using (congrArg List.reverse e).symm
  have tail : Height.three∉T.reverse := by simpa using no
  exact W19FinishTailTriangle.certificate u .three .two .three U S P.reverse T.reverse eq low
    (fun t _ => by cases t <;> decide) (by decide) (belowTwo tail)

theorem necessary (g : Family) (u : Height) (xs : List Height)
    (hl : g.leftRecord=architectRecord (true,(u::xs).map val))
    (hr : g.rightRecord=architectRecord (true,List.replicate xs.length 2))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) (avoid : ¬ ExactTriangle g) :
    u=.one ∧ ∃ L M S : List Height,xs=L++ .two::(M++ .three::S) ∧
      (∀ t∈L,t=.one) ∧ .three∉M := by
  by_cases top : u=.three
  · subst u
    exact (avoid (W19FirstHostTriangle.triangle g .three xs (List.replicate xs.length .two)
      (by simp) (fun t _ => by cases t <;> decide) hl (by simpa [val] using hr) floor win)).elim
  by_cases exists3 : Height.three∈xs
  · obtain ⟨U,S,e,no⟩ := List.eq_append_cons_of_mem exists3
    have notFit : ¬∀ t∈U,val t≤val u := by
      intro fit
      obtain ⟨a,b,c,ks,aa,ab,ba,bb,ca,cb,o⟩ := firstPeak u U S fit
      apply avoid
      exact W19GapSchedule.triangle g a b c _ _ _ (by simpa [e] using hl)
        (by simpa [e,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr) aa ab ba bb ca cb o floor win
    have u1 : u=.one := by
      cases u with
      | one => rfl
      | two => exact (notFit (belowTwo no)).elim
      | three => contradiction
    subst u
    have two : Height.two∈U := by
      by_contra no2
      apply notFit
      intro t ht
      cases t <;> first | decide | exact (no ht).elim | exact (no2 ht).elim
    obtain ⟨L,M,split,n2⟩ := List.eq_append_cons_of_mem two
    refine ⟨rfl,L,M,S,by simp [e,split,List.append_assoc],?_,?_⟩
    · intro t ht
      cases t with
      | one => rfl
      | two => exact (n2 ht).elim
      | three => exact (no (by simp [split,ht])).elim
    · intro hm;exact no (by simp [split,hm])
  · apply False.elim
    apply avoid
    apply W19MaximumBarrier.dominatingRight g u xs (List.replicate xs.length .two) (by simp) _ hl (by simpa [val] using hr) floor win
    intro t ht j hj
    obtain rfl := List.eq_of_mem_replicate hj
    exact belowTwo (by simp [Ne.symm top,exists3]) t ht

theorem missedExample : W19AnalyticCover.recognizes [.one,.three,.one] [.two,.two]=false ∧
    Certified [1,3,1] [2,2] := ⟨by decide,firstPeak .one [] [.one] (by simp)⟩
end W19FlatTwoBarrier
