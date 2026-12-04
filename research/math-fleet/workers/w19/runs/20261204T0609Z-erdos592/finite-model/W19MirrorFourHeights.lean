/- SPDX-License-Identifier: Apache-2.0
The physical U(p) constructor transfers the last-maximum four-height
criterion to the genuine fixed-record game. It combines with S(q) to cover
flat-one right records with any non-bottom endpoint of the left record.
-/
import W19FourHeights
import W19LastHostTriangle
import W19ReverseCrossHostTriangle
namespace W19MirrorFourHeights
open W19AlignedPhysicalTrees W19ExactChoices W19ExactWord W19GapSchedule

private theorem lastMax (u : Height) (xs : List Height) :
    ∃ P h S,u::xs=P++h::S ∧ (∀ t∈S,val t<val h) ∧ ∀ t∈u::xs,val t≤val h := by
  induction xs generalizing u with
  | nil => exact ⟨[],u,[],rfl,by simp,by simp⟩
  | cons v xs ih =>
    obtain ⟨P,h,S,eq,later,bound⟩ := ih v
    by_cases le : val u≤val h
    · refine ⟨u::P,h,S,congrArg (List.cons u) eq,later,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact le
      · exact bound _ ht
    · refine ⟨[],u,v::xs,rfl,?_,?_⟩
      · intro t ht;have := bound t ht;omega
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact le_rfl
        · have := bound t ht;omega

theorem endpointTriangle (g : Family) (u w : Height) (xs Y beforeLast : List Height)
    (size : xs.length=Y.length) (last : beforeLast++[w]=u::xs) (lower : ∃ a : Height,val a<val w)
    (fit : ∀ y∈Y,val y≤val u) (hl : g.leftRecord=architectRecord (true,(u::xs).map val))
    (hr : g.rightRecord=architectRecord (true,Y.map val)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨P,h,afterHost,eq,later,global⟩ := lastMax u xs
  have lengthEq := congrArg List.length eq
  rw [eq] at global hl
  cases afterHost with
  | nil =>
    exact W19LastHostTriangle.triangle g P h Y (by simp at lengthEq;omega)
      (fun t ht => global t (List.mem_append_left _ ht)) hl hr floor win
  | cons s ss =>
    obtain ⟨S,w',tail⟩ := W19HeardPivot.splitLast s ss
    have head : P++h::(S++[w'])=u::xs := by rw [tail,←eq]
    have ends : (P++h::S)++[w']=beforeLast++[w] := by simpa [List.append_assoc] using head.trans last.symm
    have same : w'=w := (List.append_singleton_inj.mp ends).2
    subst w'
    rw [←tail] at later global hl
    cases Y with
    | nil =>
      simp at size
      simp [size] at lengthEq;omega
    | cons v ys =>
      obtain ⟨Z,j,sy⟩ := W19HeardPivot.splitLast v ys
      have yz := congrArg List.length sy
      have xl := congrArg List.length head
      have zlen : Z.length=P.length+S.length := by simp at size xl yz;omega
      let Q := Z.take P.length
      let T := Z.drop P.length
      have spl : Q++T=Z := List.take_append_drop ..
      have align : P.length=Q.length := by simp [Q,zlen]
      have rest : S.length=T.length := by simp [T,zlen]
      have py : Q++T++[j]=v::ys := by rw [spl,sy]
      have sb : ∀t∈S,val t<val h := fun t ht => later t (List.mem_append_left _ ht)
      have pb : ∀t∈P++h::S,val t≤val h := by
        intro t ht
        apply global t
        simpa only [List.append_assoc,List.cons_append] using List.mem_append_left [w] ht
      have fitTail : ∀t∈T++[j],val t≤val u := by
        intro t ht
        apply fit t
        rw [←py,List.append_assoc]
        exact List.mem_append_right _ ht
      obtain ⟨a,b,c⟩ := W19FourHeights.lastMaximumBounds u h w S (P++h::S) (T++[j]) sb pb lower fitTail
      exact W19ReverseCrossHostTriangle.triangle g u h w j P Q S T xs align rest head a b c hl
        (by simpa [py] using hr) floor win

theorem flatOne (g : Family) (u w : Height) (xs beforeLast : List Height)
    (last : beforeLast++[w]=u::xs) (endpoints : 1<val u ∨ 1<val w)
    (hl : g.leftRecord=architectRecord (true,(u::xs).map val))
    (hr : g.rightRecord=architectRecord (true,(List.replicate xs.length Height.one).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  have above (t : Height) : 1≤val t := by cases t <;> decide
  have fits (t : Height) : ∀ y∈List.replicate xs.length Height.one,val y≤val t := by
    intro y hy
    obtain rfl := List.eq_of_mem_replicate hy
    exact above t
  rcases endpoints with first|final
  · exact W19FourHeights.endpointTriangle g u w xs _ beforeLast (by simp) last ⟨.one,first⟩
      (fits w) hl hr floor win
  · exact endpointTriangle g u w xs _ beforeLast (by simp) last ⟨.one,final⟩
      (fits u) hl hr floor win
end W19MirrorFourHeights
