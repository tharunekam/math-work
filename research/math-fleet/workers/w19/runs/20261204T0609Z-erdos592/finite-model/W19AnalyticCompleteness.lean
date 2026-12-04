/- SPDX-License-Identifier: Apache-2.0
Completeness of the executable host test for adjacent maximal gaps,
including every flat-three right profile and both endpoint cases.
-/
import W19AnalyticCover
namespace W19AnalyticCompleteness
open W19AlignedPhysicalTrees W19GapSchedule W19CertifiedCover
open private Pivot Pivot.mk pivots test fits above from W19AnalyticCover

private theorem reaches (P Q : List Height) (h : Height) (S R p q : List Height) (align : P.length=Q.length) :
    (Pivot.mk (p++P) (q++Q) h S R)∈pivots p q (P++h::S) (Q++R) := by
  induction P generalizing Q p q with
  | nil =>
    obtain rfl : Q=[] := List.eq_nil_of_length_eq_zero align.symm
    cases R <;> simp [pivots]
  | cons i P ih =>
    cases Q with
    | nil => simp at align
    | cons j Q =>
      apply List.mem_cons_of_mem
      simpa [List.append_assoc] using ih Q (p++[i]) (q++[j]) (by simpa using align)

private theorem found (P Q : List Height) (h : Height) (S R : List Height) (align : P.length=Q.length)
    (pass : ∀ u xs, P++h::S=u::xs →
      test u ((u::xs).getLastD .one) xs (u::xs).dropLast (Pivot.mk P Q h S R)=true) :
    W19AnalyticCover.recognizes (P++h::S) (Q++R)=true := by
  cases eq : P++h::S with
  | nil => simp at eq
  | cons u xs =>
    apply List.any_eq_true.mpr
    refine ⟨(Pivot.mk P Q h S R),?_,pass u xs eq⟩
    rw [←eq]
    exact reaches P Q h S R [] [] align

theorem adjacent (P Q S R : List Height) (h : Height) (align : P.length=Q.length)
    (big : ∀ t∈P++h::S,val t≤val h)
    (adj : (∃ j,R.head?=some j ∧ val h≤val j) ∨ (∃ j,Q.getLast?=some j ∧ val h≤val j)) :
    W19AnalyticCover.recognizes (P++h::S) (Q++R)=true := by
  apply found P Q h S R align
  intro u xs eq
  have within : fits (u::xs) h=true := by
    apply List.all_eq_true.mpr
    intro t ht
    exact decide_eq_true (big t (eq ▸ ht))
  have hit : above h R.head?=true ∨ above h Q.getLast?=true := by
    rcases adj with ⟨j,e,le⟩|⟨j,e,le⟩
    · left;rw [e];exact decide_eq_true le
    · right;rw [e];exact decide_eq_true le
  simp only [test,Bool.or_eq_true,Bool.and_eq_true]
  exact Or.inr ⟨within,hit⟩

private theorem first (h : Height) (S Y : List Height) (big : ∀ t∈S,val t≤val h) :
    W19AnalyticCover.recognizes (h::S) Y=true := by
  apply found [] [] h S Y rfl
  intro u xs eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  simp [test,fits]
  exact Or.inl (Or.inl big)

private theorem maximum (a : Height) (xs : List Height) : ∃ h∈a::xs,∀ t∈a::xs,val t≤val h := by
  induction xs generalizing a with
  | nil => exact ⟨a,by simp,by simp⟩
  | cons b xs ih =>
    obtain ⟨h,mem,bound⟩ := ih b
    by_cases le : val a≤val h
    · exact ⟨h,List.mem_cons_of_mem _ mem,by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact le
        · exact bound _ ht⟩
    · exact ⟨a,by simp,by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact le_rfl
        · have := bound t ht;omega⟩

theorem dominating (u : Height) (xs Y : List Height) (size : xs.length=Y.length)
    (dom : ∀ x∈u::xs,∀ y∈Y,val x≤val y) : W19AnalyticCover.recognizes (u::xs) Y=true := by
  obtain ⟨h,mem,big⟩ := maximum u xs
  obtain ⟨P,S,e⟩ := List.append_of_mem mem
  cases P with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact first u xs Y (fun t ht => big t (List.mem_cons_of_mem _ ht))
  | cons i P =>
    let Q := Y.take (P.length+1)
    let R := Y.drop (P.length+1)
    have n := congrArg List.length e
    simp at n
    have eql : (i::P).length=Q.length := by simp [Q,←size];omega
    have non : Q≠[] := by intro he;rw [he] at eql;simp at eql
    let j := Q.getLast non
    have hj : Q.getLast?=some j := List.getLast?_eq_some_getLast non
    have jm : j∈Y := List.mem_of_mem_take (List.mem_of_getLast? hj)
    have decomp : Q++R=Y := List.take_append_drop ..
    rw [e,←decomp]
    exact adjacent _ _ _ _ h eql (by rwa [←e]) (Or.inr ⟨j,hj,dom h mem j jm⟩)

theorem flatThree (u : Height) (xs : List Height) :
    W19AnalyticCover.recognizes (u::xs) (List.replicate xs.length .three)=true := by
  apply dominating _ _ _ (by simp)
  intro t _ j hj
  obtain rfl := List.eq_of_mem_replicate hj
  cases t <;> decide

theorem flatThreeEntry (u : Height) (xs : List Height) : ∃ e : Entry,Checks e=true ∧
    e.leftRecord=architectRecord (true,(u::xs).map val) ∧
    e.rightRecord=architectRecord (true,List.replicate xs.length 3) := by
  simpa [val] using W19AnalyticCover.entry _ _ (flatThree u xs) (by simp) (by simp)
end W19AnalyticCompleteness
