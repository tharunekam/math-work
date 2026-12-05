import Init

/-! Finite conditions for the exact four-red shape in a 69-cell progression. -/

namespace Green17Four69

def shape (x y z w : Nat) := decide (13≤x ∧ x≤16 ∧ y=x ∧ z+12=x ∧ w=z)
def triple (x y z w : Nat) := decide (
  x+(34+z)=2*(17+y) ∨ x+(51+w)=2*(17+y) ∨
  x+(51+w)=2*(34+z) ∨ (17+y)+(51+w)=2*(34+z))
def misses (a d k : Nat) := decide (k<a ∨ a+16*d<k ∨ k%d≠a%d)
def check (x y z w tag : Nat) :=
  let a := tag/4
  let d := tag%4+1
  shape x y z w || triple x y z w ||
    (decide (a+16*d<69) && misses a d x && misses a d (17+y) &&
      misses a d (34+z) && misses a d (51+w))
def Good (x y z w : Nat) : Prop :=
  shape x y z w=true ∨ triple x y z w=true ∨
  ∃ a d : Nat, 0<d ∧ a+16*d<69 ∧ misses a d x=true ∧ misses a d (17+y)=true ∧
    misses a d (34+z)=true ∧ misses a d (51+w)=true
theorem of_check {x y z w tag : Nat} (p : check x y z w tag=true) : Good x y z w := by
  unfold check at p
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at p
  rcases p with (l|m)|⟨⟨⟨⟨bd,k⟩,s⟩,u⟩,v⟩
  · exact Or.inl l
  · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr ⟨_,_,by omega,bd,k,s,u,v⟩)

theorem unordered (x y z w : Fin 17) (outside : x.val<y.val ∨ y.val<z.val ∨ z.val<w.val) :
    Good x.val y.val z.val w.val := by
  apply Or.inr
  apply Or.inr
  rcases outside with h|h|h
  · exact ⟨x.val+1,1,by decide,by omega,by simp [misses],by simp [misses] <;> omega,
      by simp [misses] <;> omega,by simp [misses] <;> omega⟩
  · exact ⟨18+y.val,1,by decide,by omega,by simp [misses] <;> omega,by simp [misses] <;> omega,
      by simp [misses] <;> omega,by simp [misses] <;> omega⟩
  · exact ⟨35+z.val,1,by decide,by omega,by simp [misses] <;> omega,by simp [misses] <;> omega,
      by simp [misses] <;> omega,by simp [misses] <;> omega⟩

abbrev Verified := ∀ x y z w : Fin 17, Good x.val y.val z.val w.val

#print axioms of_check
#print axioms unordered
end Green17Four69
