import Embed12Rules

/-! A coloring can be reduced to a minimal set hitting every original blue progression, while keeping any prescribed sites fixed. -/
namespace Green17Private

def Hits (r : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0<d → a+16*d<278 → ∃ j : Nat, j<17 ∧ r (a+j*d)=true

def Subcolor (s r : Nat → Bool) : Prop := ∀ i : Nat, s i=true → r i=true

def PrivateRow (r : Nat → Bool) (i : Nat) : Prop :=
  ∃ a d : Nat, 0<d ∧ a+16*d<278 ∧ (∃ j : Nat, j<17 ∧ a+j*d=i) ∧
    ∀ k : Nat, k<17 → r (a+k*d)=true → a+k*d=i

def erase (r : Nat → Bool) (i j : Nat) : Bool := if j=i then false else r j

theorem private_subcolor {s r : Nat → Bool} (sub : Subcolor s r) {i : Nat}
    (priv : PrivateRow r i) : PrivateRow s i := by
  obtain ⟨a,d,pos,room,contains,uniqueRed⟩ := priv
  exact ⟨a,d,pos,room,contains,fun k hk red => uniqueRed k hk (sub _ red)⟩

theorem private_of_no_erase (r : Nat → Bool) (hits : Hits r) (i : Nat)
    (blocked : ¬ Hits (erase r i)) : PrivateRow r i := by
  apply Classical.byContradiction
  intro no
  apply blocked
  intro a d pos room
  by_cases other : ∃ j : Nat, j<17 ∧ a+j*d≠i ∧ r (a+j*d)=true
  · obtain ⟨j,hj,ne,red⟩ := other
    exact ⟨j,hj,by simpa only [erase,if_neg ne] using red⟩
  · apply False.elim
    apply no
    obtain ⟨j,hj,red⟩ := hits a d pos room
    have uniqueRed : ∀ k : Nat, k<17 → r (a+k*d)=true → a+k*d=i := by
      intro k hk rk
      apply Classical.byContradiction
      intro ne
      exact other ⟨k,hk,ne,rk⟩
    exact ⟨a,d,pos,room,⟨j,hj,uniqueRed j hj red⟩,uniqueRed⟩

theorem thin (todo : List Nat) (r : Nat → Bool) (hits : Hits r) :
    ∃ s : Nat → Bool, Subcolor s r ∧ Hits s ∧
      (∀ j : Nat, j∉todo → s j=r j) ∧
      (∀ j∈todo, s j=true → PrivateRow s j) := by
  induction todo generalizing r with
  | nil =>
    refine ⟨r,fun _ h => h,hits,fun _ _ => rfl,?_⟩
    intro j member
    simp at member
  | cons i rest ih =>
    by_cases cut : Hits (erase r i)
    · obtain ⟨s,below,keep,outside,essential⟩ := ih (erase r i) cut
      have through : Subcolor (erase r i) r := by
        intro j yes
        by_cases eqn : j=i
        · have clash : false=true := by simpa only [erase,if_pos eqn] using yes
          contradiction
        · simpa only [erase,if_neg eqn] using yes
      refine ⟨s,fun j h => through j (below j h),keep,?_,?_⟩
      · intro j absent
        have ne : j≠i := fun e => absent (List.mem_cons.mpr (Or.inl e))
        have nr : j∉rest := fun m => absent (List.mem_cons.mpr (Or.inr m))
        rw [outside j nr]
        simp only [erase,if_neg ne]
      · intro j member red
        rcases List.mem_cons.mp member with eqn|inside
        · subst j
          have bad := below i red
          simp [erase] at bad
        · exact essential j inside red
    · obtain ⟨s,below,keep,outside,essential⟩ := ih r hits
      refine ⟨s,below,keep,?_,?_⟩
      · intro j absent
        exact outside j (fun m => absent (List.mem_cons.mpr (Or.inr m)))
      · intro j member red
        rcases List.mem_cons.mp member with eqn|inside
        · subst j
          exact private_subcolor below (private_of_no_erase r hits i cut)
        · exact essential j inside red

theorem original_with_pins (r : Nat → Bool) (m : Green17Embed12.Coloring r) (pinnedSite : Nat → Bool) :
    ∃ s : Nat → Bool, Subcolor s r ∧ Green17Embed12.Coloring s ∧
      (∀ j : Nat, pinnedSite j=true → s j=r j) ∧
      (∀ j : Nat, j<278 → pinnedSite j=false → s j=true → PrivateRow s j) := by
  let todo := (List.range 278).filter (fun j => !(pinnedSite j))
  obtain ⟨s,sub,blue,unchanged,chosen⟩ := thin todo r m.hit
  have geometry : Green17Embed12.Coloring s :=
    ⟨fun a d pos room x y z => m.free a d pos room (sub _ x) (sub _ y) (sub _ z),blue⟩
  refine ⟨s,sub,geometry,?_,?_⟩
  · intro j hj
    apply unchanged
    intro mem
    have h := (List.mem_filter.mp mem).2
    simp [hj] at h
  · intro j room allow red
    exact chosen j (List.mem_filter.mpr ⟨List.mem_range.mpr room,by simp [allow]⟩) red

#print axioms private_of_no_erase
#print axioms thin
#print axioms original_with_pins
end Green17Private
