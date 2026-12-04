/- SPDX-License-Identifier: Apache-2.0
At every global X maximum in a triangle-avoiding fixed-record win there are
two distinct adjacent Y entries strictly below it. In particular all flat-three
right profiles are impossible for a triangle-avoiding win, for arbitrary X.
-/
import W19LeftHostTriangle
import W19LastHostTriangle
namespace W19MaximumBarrier
open W19AlignedPhysicalTrees W19GapSchedule W19ExactChoices W19ExactWord

theorem barrier (g : Family) (P S Y : List Height) (h : Height) (size : (P++h::S).length=Y.length+1)
    (big : ∀ a∈P++h::S,val a≤val h) (hl : g.leftRecord=architectRecord (true,(P++h::S).map val))
    (hr : g.rightRecord=architectRecord (true,Y.map val)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) (avoid : ¬ExactTriangle g) :
    ∃ (Q R : List Height) (j k : Height),Y=Q++j::k::R ∧ P.length=Q.length+1 ∧ S.length=R.length+1 ∧
      val j<val h ∧ val k<val h := by
  cases P with
  | nil =>
    exact (avoid (W19FirstHostTriangle.triangle g h S Y (by simpa using size.symm)
      (fun a ha => big a (by simp [ha])) hl hr floor win)).elim
  | cons p ps =>
    cases S with
    | nil =>
      exact (avoid (W19LastHostTriangle.triangle g (p::ps) h Y (by simpa using size.symm)
        (fun a ha => big a (List.mem_append_left _ ha)) hl hr floor win)).elim
    | cons s ss =>
      let Q := Y.take ps.length
      let tail := Y.drop ps.length
      have nY : Y.length=ps.length+ss.length+2 := by simp at size;omega
      have nQ : Q.length=ps.length := by simp [Q,nY];omega
      have nt : tail.length=ss.length+2 := by simp [tail,nY];omega
      have ends : ∃ j k R, tail=j::k::R := by
        cases e : tail with
        | nil => rw [e] at nt;simp at nt
        | cons j t =>
          cases f : t with
          | nil => rw [e,f] at nt;simp at nt
          | cons k R => exact ⟨j,k,R,rfl⟩
      obtain ⟨j,k,R,ht⟩ := ends
      have eq : Y=Q++j::k::R := by rw [←ht];exact (List.take_append_drop ..).symm
      have nR : R.length=ss.length := by rw [ht] at nt;simp at nt;omega
      refine ⟨Q,R,j,k,eq,by simp [nQ],by simp [nR],?_,?_⟩
      · by_contra! large
        apply avoid
        apply W19LeftHostTriangle.triangle g (p::ps) Q (s::ss) (k::R) h j
          (by simp [nQ]) (by simp [nR]) big large hl _ floor win
        simpa [←eq] using hr
      · by_contra! large
        apply avoid
        apply W19MiddleHostTriangle.triangle g (p::ps) (Q++[j]) (s::ss) R h k
          (by simp [nQ]) (by simp [nR]) big large hl _ floor win
        simpa [eq,List.append_assoc] using hr

private theorem maxOn (a : Height) (xs : List Height) :
    ∃ h∈a::xs,∀ t∈a::xs,val t≤val h := by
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

theorem dominatingRight (g : Family) (a : Height) (xs Y : List Height) (size : xs.length=Y.length)
    (dom : ∀ x∈a::xs,∀ y∈Y,val x≤val y) (hl : g.leftRecord=architectRecord (true,(a::xs).map val))
    (hr : g.rightRecord=architectRecord (true,Y.map val)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  by_contra no
  obtain ⟨h,mem,big⟩ := maxOn a xs
  obtain ⟨P,S,eq⟩ := List.append_of_mem mem
  obtain ⟨Q,R,j,k,e,_,_,low,_⟩ := barrier g P S Y h (by rw [←eq];simp [size])
    (by rwa [←eq]) (by rwa [←eq]) hr floor win no
  have con := dom h mem j (by simp [e])
  omega

theorem flatThree (g : Family) (a : Height) (xs : List Height)
    (hl : g.leftRecord=architectRecord (true,(a::xs).map val))
    (hr : g.rightRecord=architectRecord (true,(List.replicate xs.length Height.three).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  refine dominatingRight g a xs (List.replicate xs.length .three) (by simp) ?_ hl hr floor win
  intro t _ u hu
  obtain rfl := List.eq_of_mem_replicate hu
  cases t <;> decide
end W19MaximumBarrier
