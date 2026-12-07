import Init
namespace E19Sixteen.Lists

variable {α : Type}

def ThreeDifferent (A B C : α → Prop) : Prop :=
  ∃ a b c, A a ∧ B b ∧ C c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def Two (A : α → Prop) : Prop := ∃ a b, A a ∧ A b ∧ a ≠ b

private theorem two_avoid {A : α → Prop} (h : Two A) (x : α) :
    ∃ a, A a ∧ a ≠ x := by
  obtain ⟨a,b,ha,hb,ab⟩ := h
  by_cases hax : a = x
  · exact ⟨b,hb,fun hbx => ab (hax.trans hbx.symm)⟩
  · exact ⟨a,ha,hax⟩

private theorem three_avoid {A : α → Prop} (h : ThreeDifferent A A A) (x y : α) :
    ∃ a, A a ∧ a ≠ x ∧ a ≠ y := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := h
  by_cases ax : a = x
  · by_cases bx : b = x
    · exact False.elim (ab (ax.trans bx.symm))
    · by_cases by' : b = y
      · exact ⟨c,hc,fun e => ac (ax.trans e.symm),fun e => bc (by'.trans e.symm)⟩
      · exact ⟨b,hb,bx,by'⟩
  · by_cases ay : a = y
    · by_cases bx : b = x
      · exact ⟨c,hc,fun e => bc (bx.trans e.symm),fun e => ac (ay.trans e.symm)⟩
      · by_cases by' : b = y
        · exact False.elim (ab (ay.trans by'.symm))
        · exact ⟨b,hb,bx,by'⟩
    · exact ⟨a,ha,ax,ay⟩

private theorem remaining_two {A : α → Prop} (h : ThreeDifferent A A A) (x : α) :
    Two (fun a => A a ∧ a ≠ x) := by
  obtain ⟨u,hu,ux,_⟩ := three_avoid h x x
  obtain ⟨v,hv,vx,vu⟩ := three_avoid h x u
  exact ⟨u,v,⟨hu,ux⟩,⟨hv,vx⟩,Ne.symm vu⟩

private theorem subset_of_failure {A B C : α → Prop}
    (twoB : Two B) (twoC : Two C) (bad : ¬ ThreeDifferent A B C) :
    ∀ a, A a → C a := by
  intro a ha
  by_cases hc : C a
  · exact hc
  · obtain ⟨b,hb,ba⟩ := two_avoid twoB a
    obtain ⟨c,hc',cb⟩ := two_avoid twoC b
    exact False.elim (bad ⟨a,b,c,ha,hb,hc',Ne.symm ba,
      fun h => hc (h ▸ hc'), Ne.symm cb⟩)

private theorem failure_sets {A B C : α → Prop} (twoA : Two A) (twoB : Two B)
    (twoC : Two C) (bad : ¬ ThreeDifferent A B C) : ∀ a, A a ↔ B a := by
  have ac := subset_of_failure twoB twoC bad
  have bca : ¬ ThreeDifferent B C A := by
    rintro ⟨b,c,a,hb,hc,ha,bc,ba,ca⟩
    exact bad ⟨a,b,c,ha,hb,hc,Ne.symm ba,Ne.symm ca,bc⟩
  have ba := subset_of_failure twoC twoA bca
  have cab : ¬ ThreeDifferent C A B := by
    rintro ⟨c,a,b,hc,ha,hb,ca,cb,ab⟩
    exact bad ⟨a,b,c,ha,hb,hc,ab,Ne.symm ca,Ne.symm cb⟩
  have cb := subset_of_failure twoA twoB cab
  exact fun a => ⟨fun ha => cb a (ac a ha),ba a⟩

/-- A failed second star determines the first color on the first star uniquely.
The first color is the only point of U outside V. -/
private theorem unique_bad_first {U V W : α → Prop}
    (hu : ThreeDifferent U U U) (hv : ThreeDifferent V V V) (hw : ThreeDifferent W W W)
    {a b c : α} (ab : a ≠ b)
    (bad : ¬ ThreeDifferent (fun u => U u ∧ u ≠ a)
      (fun v => V v ∧ v ≠ b) (fun w => W w ∧ w ≠ c)) :
    U a ∧ ¬ V a ∧ ∀ x, U x → x ≠ a → V x := by
  have eq := failure_sets (remaining_two hu a) (remaining_two hv b) (remaining_two hw c) bad
  have only : ∀ x, U x → x ≠ a → V x := fun x hx xa => ((eq x).mp ⟨hx,xa⟩).1
  have nva : ¬ V a := fun va => ((eq a).mpr ⟨va,ab⟩).2 rfl
  have ua : U a := by
    by_cases ha : U a
    · exact ha
    · obtain ⟨z,hz,zc,_⟩ := three_avoid hw c c
      obtain ⟨y,hy,yb,yz⟩ := three_avoid hv b z
      obtain ⟨x,hx,xy,xz⟩ := three_avoid hu y z
      exact False.elim (bad ⟨x,y,z,⟨hx,fun xa => ha (xa ▸ hx)⟩,⟨hy,yb⟩,⟨hz,zc⟩,xy,xz,yz⟩)
  exact ⟨ua,nva,only⟩

/-- Six arbitrary lists, each with at least three colors, properly edge-color K₂,₃.
A,B,C are the three lists at one degree-three vertex; U,V,W are the opposite lists
at the other degree-three vertex. Equal column indices denote incident edges. -/
theorem twoByThree (A B C U V W : α → Prop)
    (hA : ThreeDifferent A A A) (hB : ThreeDifferent B B B) (hC : ThreeDifferent C C C)
    (hU : ThreeDifferent U U U) (hV : ThreeDifferent V V V) (hW : ThreeDifferent W W W) :
    ∃ a b c, A a ∧ B b ∧ C c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ThreeDifferent (fun u => U u ∧ u ≠ a) (fun v => V v ∧ v ≠ b)
        (fun w => W w ∧ w ≠ c) := by
  have first : ∃ a, A a := by obtain ⟨a,_,_,ha,_,_,_,_,_⟩ := hA; exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := first
  obtain ⟨b,hb,ba,_⟩ := three_avoid hB a a
  obtain ⟨c,hc,ca,cb⟩ := three_avoid hC a b
  by_cases one : ThreeDifferent (fun u => U u ∧ u ≠ a) (fun v => V v ∧ v ≠ b) (fun w => W w ∧ w ≠ c)
  · exact ⟨a,b,c,ha,hb,hc,Ne.symm ba,Ne.symm ca,Ne.symm cb,one⟩
  obtain ⟨_,_,forced⟩ := unique_bad_first hU hV hW (Ne.symm ba) one
  obtain ⟨a',ha',aa,_⟩ := three_avoid hA a a
  obtain ⟨b',hb',ba',_⟩ := three_avoid hB a' a'
  obtain ⟨c',hc',ca',cb'⟩ := three_avoid hC a' b'
  refine ⟨a',b',c',ha',hb',hc',Ne.symm ba',Ne.symm ca',Ne.symm cb',?_⟩
  by_cases two : ThreeDifferent (fun u => U u ∧ u ≠ a') (fun v => V v ∧ v ≠ b') (fun w => W w ∧ w ≠ c')
  · exact two
  obtain ⟨ua,nva,_⟩ := unique_bad_first hU hV hW (Ne.symm ba') two
  exact False.elim (nva (forced a' ua aa))

#print axioms twoByThree
end E19Sixteen.Lists
