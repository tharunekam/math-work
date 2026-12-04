/- SPDX-License-Identifier: Apache-2.0
Every nonempty finite ternary left gap profile and its correctly sized
flat-one right profile give an exact triangle in the original winning game.
-/
import W19FlatHardShape
import W19LastHostTriangle
import W19CrossHostTriangle
import W19ReverseCrossHostTriangle
namespace W19AllFlatOne
open W19AlignedPhysicalTrees W19ExactChoices W19ExactWord W19GapSchedule
  W19PrefixGraft W19FlatHardShape

private def ridge (u : Height) (U : List Height) (h : Height) (V : List Height) (w : Height) :=
  u::(U++h::(V++[w]))

private theorem easyS (u w : Height) (U V : List Height) (h : Height) (low : ∀ t∈U,val t≤val u)
    (high : ∀ t∈U++h::(V++[w]),val t≤val h) :
    Certified ((ridge u U h V w).map val) (List.replicate ((ridge u U h V w).length-1) 1) := by
  let Q := List.replicate U.length Height.one
  let R := List.replicate (V++[w]).length Height.one
  have bot : val .one≤val w := by cases w <;> decide
  have safe : ∀ t∈Height.one::Q,val t≤val w := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact bot
    · obtain rfl := List.eq_of_mem_replicate ht;exact bot
  obtain ⟨a,b,c,ks,aa,ab,ba,bb,ca,cb,o⟩ := W19CrossHostTriangle.realize u h .one w
    U Q (V++[w]) R (u::(U++h::V)) (by simp [Q]) (by simp [R]) (by simp [List.append_assoc]) low high safe
  have eq : (Height.one::(Q++R)).map val=List.replicate ((ridge u U h V w).length-1) 1 := by
    have len : (Height.one::(Q++R)).length=(ridge u U h V w).length-1 := by simp [ridge,Q,R];omega
    rw [←len,List.map_eq_replicate_iff]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rfl
    · rcases List.mem_append.mp hx with a|b
      · obtain rfl := List.eq_of_mem_replicate a;rfl
      · obtain rfl := List.eq_of_mem_replicate b;rfl
  exact ⟨a,b,c,ks,aa,ab,eq ▸ ba,bb,eq ▸ ca,eq ▸ cb,o⟩

private theorem easyU (u w : Height) (U V : List Height) (low : ∀ t∈V,val t≤val w) :
    Certified ((ridge u U .three V w).map val) (List.replicate ((ridge u U .three V w).length-1) 1) := by
  let Q := List.replicate (U.length+1) Height.one
  let T := List.replicate V.length Height.one
  have bot : val .one≤val u := by cases u <;> decide
  have safe : ∀ t∈T++[Height.one],val t≤val u := by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · obtain rfl := List.eq_of_mem_replicate ht;exact bot
    · obtain rfl := List.mem_singleton.mp ht;exact bot
  obtain ⟨a,b,c,ks,aa,ab,ba,bb,ca,cb,o⟩ := W19ReverseCrossHostTriangle.realize u .three w .one
    (u::U) Q V T (U++ .three::(V++[w])) (by simp [Q]) (by simp [T]) rfl low
      (fun k _ => by cases k <;> decide) safe
  have eq : (Q++T++[Height.one]).map val=List.replicate ((ridge u U .three V w).length-1) 1 := by
    have len : (Q++T++[Height.one]).length=(ridge u U .three V w).length-1 := by simp [Q,T,ridge];omega
    rw [←len,List.map_eq_replicate_iff]
    intro x hx
    rcases List.mem_append.mp hx with pq|r
    · rcases List.mem_append.mp pq with a|b
      · obtain rfl := List.eq_of_mem_replicate a;rfl
      · obtain rfl := List.eq_of_mem_replicate b;rfl
    · obtain rfl := List.mem_singleton.mp r;rfl
  exact ⟨a,b,c,ks,aa,ab,eq ▸ ba,bb,eq ▸ ca,eq ▸ cb,o⟩

private theorem onesOnly (l : List Height) (no2 : Height.two∉l) (no3 : Height.three∉l) :
    ∀ t∈l,val t≤1 := by
  intro t ht
  cases t with
  | one => decide
  | two => exact (no2 ht).elim
  | three => exact (no3 ht).elim

private theorem unitEnds (interior : List Height) :
    Certified ((Height.one::(interior++[.one])).map val) (List.replicate (interior.length+1) 1) := by
  by_cases three : Height.three∈interior
  · obtain ⟨U,V,eq,prior⟩ := List.eq_append_cons_of_mem three
    have cover : Certified ((ridge .one U .three V .one).map val) (List.replicate ((ridge .one U .three V .one).length-1) 1) := by
      by_cases two : Height.two∈U
      · by_cases after : Height.two∈V ∨ Height.three∈V
        · exact W19FlatHardShape.certificate U V prior two after
        · exact easyU .one .one U V (onesOnly V (fun h => after (Or.inl h)) (fun h => after (Or.inr h)))
      · exact easyS .one .one U V .three (onesOnly U two prior) (fun t _ => by cases t <;> decide)
    simpa [ridge,eq,List.append_assoc,Nat.add_assoc] using cover
  · by_cases two : Height.two∈interior
    · obtain ⟨U,V,eq,prior⟩ := List.eq_append_cons_of_mem two
      have no3 : Height.three∉U := fun h => three (by simp [eq,h])
      have hi : ∀ t∈U++Height.two::(V++[.one]),val t≤val .two := by
        intro t ht
        cases t with
        | one => decide
        | two => decide
        | three =>
          apply (three ?_).elim
          rw [eq]
          simpa [List.mem_append] using ht
      have cover := easyS .one .one U V .two (onesOnly U prior no3) hi
      simpa [ridge,eq,List.append_assoc,Nat.add_assoc] using cover
    · have bound := onesOnly interior two three
      let Y := List.replicate (interior.length+1) Height.one
      obtain ⟨a,b,c,aa,ab,ba,bb,ca,cb,o⟩ := W19FirstHostTriangle.realize .one (interior++[.one]) Y
        (by simp [Y]) (by intro t ht;rcases List.mem_append.mp ht with e|e;exact bound _ e;obtain rfl := List.mem_singleton.mp e;exact le_rfl)
      exact ⟨a,b,c,_,aa,ab,by simpa [Y,val] using ba,bb,by simpa [Y,val] using ca,by simpa [Y,val] using cb,o⟩


private theorem topFirst (u : Height) (xs : List Height) (hi : ∀ t∈xs,val t≤val u) :
    Certified ((u::xs).map val) (List.replicate xs.length 1) := by
  let Y := List.replicate xs.length Height.one
  obtain ⟨a,b,c,aa,ab,ba,bb,ca,cb,o⟩ := W19FirstHostTriangle.realize u xs Y (by simp [Y]) hi
  exact ⟨a,b,c,_,aa,ab,by simpa [Y,val] using ba,bb,by simpa [Y,val] using ca,by simpa [Y,val] using cb,o⟩

private theorem topLast (P : List Height) (w : Height) (hi : ∀ t∈P,val t≤val w) :
    Certified ((P++[w]).map val) (List.replicate P.length 1) := by
  let Y := List.replicate P.length Height.one
  obtain ⟨a,b,c,aa,ab,ba,bb,ca,cb,o⟩ := W19LastHostTriangle.realize P w Y (by simp [Y]) hi
  exact ⟨a,b,c,_,by simpa using aa,by simpa using ab,by simpa [Y,val] using ba,by simpa using bb,
    by simpa [Y,val] using ca,by simpa [Y,val] using cb,o⟩

private theorem belowTwo {ls : List Height} (no : Height.three∉ls) : ∀ t∈ls,val t≤2 := by
  intro t ht
  cases t <;> first | decide | exact (no ht).elim

theorem certificate (u : Height) (xs : List Height) :
    Certified ((u::xs).map val) (List.replicate xs.length 1) := by
  cases xs using List.reverseRecOn with
  | nil => exact topFirst u [] (by simp)
  | append_singleton inside w _ =>
    by_cases u3 : u=Height.three
    · subst u;exact topFirst _ _ (fun t _ => by cases t <;> decide)
    by_cases w3 : w=Height.three
    · subst w
      simpa [List.append_assoc] using topLast (u::inside) .three (fun t _ => by cases t <;> decide)
    by_cases u2 : u=Height.two
    · subst u
      by_cases three : Height.three∈inside
      · obtain ⟨U,V,eq,prior⟩ := List.eq_append_cons_of_mem three
        have got := easyS .two w U V .three (belowTwo prior) (fun t _ => by cases t <;> decide)
        simpa [eq,ridge,List.append_assoc,Nat.add_assoc] using got
      · exact topFirst .two _ (belowTwo (by simp [three,Ne.symm w3]))
    by_cases w2 : w=Height.two
    · subst w
      by_cases three : Height.three∈inside
      · have mem : Height.three∈inside.reverse := by simpa using three
        obtain ⟨V,U,rev,n3⟩ := List.eq_append_cons_of_mem mem
        have eq : inside=U.reverse++Height.three::V.reverse := by
          simpa [List.append_assoc] using congrArg List.reverse rev
        have prior : Height.three∉V.reverse := by simpa using n3
        have got := easyU u .two U.reverse V.reverse (belowTwo prior)
        simpa [eq,ridge,List.append_assoc,Nat.add_assoc] using got
      · have prior : Height.three∉u::inside := by simp [three,Ne.symm u3]
        simpa [List.append_assoc] using topLast (u::inside) .two (belowTwo prior)
    have u1 : u=Height.one := by cases u <;> first | rfl | contradiction
    have w1 : w=Height.one := by cases w <;> first | rfl | contradiction
    subst u w
    simpa using unitEnds inside

theorem triangle (g : Family) (u : Height) (xs : List Height)
    (hl : g.leftRecord=architectRecord (true,(u::xs).map val))
    (hr : g.rightRecord=architectRecord (true,List.replicate xs.length 1))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨a,b,c,ks,aa,ab,ba,bb,ca,cb,o⟩ := certificate u xs
  exact W19GapSchedule.triangle g a b c _ _ _ hl hr aa ab ba bb ca cb o floor win
end W19AllFlatOne
