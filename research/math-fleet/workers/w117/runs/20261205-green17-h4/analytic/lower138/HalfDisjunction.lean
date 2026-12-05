import Qualified139

/-! Two original 139-cell halves give disjunctive forbidden red positions for the 21-red case. -/

namespace Green17Tight139
open Green17Prefix204

structure Original278 (f : Nat → Bool) : Prop where
  free : ∀ a d, 0<d → a+2*d<278 → f a=true → f (a+d)=true → f (a+2*d)=true → False
  hit : ∀ a d, 0<d → a+16*d<278 → ∃ t : Nat, t<17 ∧ f (a+t*d)=true

def Borders (b : Nat) : Prop := b=0 ∨ b=17 ∨ b=34 ∨ b=102 ∨ b=119 ∨ b=136

def EmptyBorders (f : Nat → Bool) (offset : Nat) : Prop :=
  ∀ b : Nat, Borders b → ∀ j : Nat, j<3 → f (offset+(b+j))=false

theorem restrict (f : Nat → Bool) (m : Original278 f) (s : Nat) (inside : s+139≤278) :
    Original (fun j => f (s+j)) where
  free a d dp lim r0 r1 r2 := by
    apply m.free (s+a) d dp (by omega) r0
    · simpa only [Nat.add_assoc] using r1
    · simpa only [Nat.add_assoc] using r2
  hit a d dp lim := by
    obtain ⟨t,ht,bit⟩ := m.hit (s+a) d dp (by omega)
    exact ⟨t,ht,by simpa only [Nat.add_assoc] using bit⟩

theorem translated_count (f : Nat → Bool) (offset start length : Nat) :
    count (fun j => f (offset+j)) start length = count f (offset+start) length := by
  induction length with
  | zero => rfl
  | succ n ih =>
    simp only [count,ih,Nat.add_assoc]

theorem empty_half (f : Nat → Bool) (m : Original278 f) (s : Nat) (inside : s+139≤278)
    (small : count f s 139≤10) : EmptyBorders f s := by
  have cap : count (fun j => f (s+j)) 0 139≤10 := by simpa [translated_count] using small
  have localModel := of_original _ (restrict f m s inside) cap
  exact forced_blue _ localModel

theorem empty_borders_of_twenty_one (f : Nat → Bool) (m : Original278 f)
    (small : count f 0 278≤21) : EmptyBorders f 0 ∨ EmptyBorders f 139 := by
  have halves := count_join f 0 139 139
  change count f 0 278=count f 0 139+count f 139 139 at halves
  by_cases h : count f 0 139≤10
  · exact Or.inl (empty_half f m 0 (by decide) h)
  · exact Or.inr (empty_half f m 139 (by decide) (by omega))

theorem cross_red_excluded (f : Nat → Bool) (m : Original278 f) (small : count f 0 278≤21)
    (a b i j : Nat) (ha : Borders a) (hb : Borders b) (hi : i<3) (hj : j<3)
    (left : f (a+i)=true) (right : f (139+(b+j))=true) : False := by
  rcases empty_borders_of_twenty_one f m small with first | second
  · have blue := first a ha i hi
    simp only [Nat.zero_add,left] at blue
    contradiction
  · have blue := second b hb j hj
    simp only [right] at blue
    contradiction

#print axioms empty_borders_of_twenty_one
#print axioms cross_red_excluded
end Green17Tight139
