import SignedKrullLevel

open Finset
open scoped BigOperators Classical

namespace Erdos132.SignedColorCapacity
open SignedValuationLevel
variable {I D P k : Type*} [AddCommGroup k]

/-- This is the upstream convention for an unordered distance multiplicity:
the number of ordered distinct pairs with the specified label, divided by two. -/
noncomputable def ordered (S : Finset I) (color : I→I→D) (d : D) : Finset (I×I) :=
  S.offDiag.filter (fun p => color p.1 p.2=d)

noncomputable def pairCount (S : Finset I) (color : I→I→D) (d : D) : ℕ :=
  (ordered S color d).card/2

theorem ordered_eq_sum (S : Finset I) (color : I→I→D) (d : D) :
    (ordered S color d).card= ∑x∈S,(neighbors S color d x).card := by
  classical
  have ends : ∀ p∈ordered S color d,p.1∈S :=
    fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) ends]
  apply sum_congr rfl
  intro x hx
  apply card_bij (fun p _ => p.2)
  · rintro ⟨a,b⟩ h
    obtain ⟨hE,eq⟩ := mem_filter.mp h
    obtain ⟨off,len⟩ := mem_filter.mp hE
    obtain ⟨_,hb,ne⟩ := mem_offDiag.mp off
    change a=x at eq
    subst a
    exact mem_filter.mpr ⟨hb,ne.symm,len⟩
  · intro p hp q hq eq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  · intro y hy
    obtain ⟨mem,ne,len⟩ := mem_filter.mp hy
    exact ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,mem,ne.symm⟩,len⟩,rfl⟩,rfl⟩

/-- Aggregate all distinct physical labels assigned to the *same* signed
difference. Every ordered edge is charged once across these colors. -/
theorem bank_capacity (S : Finset I) (C : Finset D) (color : I→I→D)
    (parent : I→P) (digit : I→k) (δ : k) (b : ℕ)
    (cap : ∀p a,(child S parent digit p a).card≤b)
    (signed : ∀ x∈S,∀ y∈S,y≠x → color x y∈C →
      parent y=parent x ∧ (digit y-digit x=δ ∨ digit y-digit x= -δ)) :
    (∑d∈C,(ordered S color d).card)≤2*(b*S.card) := by
  classical
  have row (x : I) (hx : x∈S) : (∑d∈C,(neighbors S color d x).card)≤2*b := by
    let E := S.filter (fun y => y≠x ∧ color x y∈C)
    have found : ∀y∈E,color x y∈C := fun y hy => (mem_filter.mp hy).2.2
    have part := card_eq_sum_card_fiberwise (f:=color x) found
    have fibers (d : D) (hd : d∈C) : E.filter (fun y => color x y=d)=neighbors S color d x := by
      ext y
      simp only [E,neighbors,mem_filter]
      constructor
      · rintro ⟨⟨hy,ne,_⟩,eq⟩
        exact ⟨hy,ne,eq⟩
      · rintro ⟨hy,ne,eq⟩
        exact ⟨⟨hy,ne,eq.symm ▸ hd⟩,eq⟩
    have sum : (∑d∈C,(neighbors S color d x).card)=E.card := by
      rw [part]
      exact sum_congr rfl (fun d hd => congrArg card (fibers d hd).symm)
    have sub : E⊆bank S parent digit δ x := by
      intro y hy
      obtain ⟨mem,ne,inside⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem,signed x hx y mem ne inside⟩
    rw [sum]
    exact (card_le_card sub).trans (signed_neighbors S parent digit δ x b cap)
  simp_rw [ordered_eq_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑_x∈S,2*b := sum_le_sum row
    _ = 2*(b*S.card) := by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

/-- In a nonempty bank of abundant colors, child size bound b permits
strictly fewer than b colors. This gives monochromatic banks at b=2 and
at most three colors at b=4. -/
theorem abundant_colors_lt (S : Finset I) (C : Finset D) (nonempty : C.Nonempty)
    (color : I→I→D) (parent : I→P) (digit : I→k) (δ : k) (b : ℕ)
    (cap : ∀p a,(child S parent digit p a).card≤b)
    (signed : ∀x∈S,∀y∈S,y≠x → color x y∈C →
      parent y=parent x ∧ (digit y-digit x=δ ∨ digit y-digit x= -δ))
    (abundant : ∀d∈C,S.card<pairCount S color d) : C.card<b := by
  have high (d : D) (hd : d∈C) : 2*(S.card+1)≤(ordered S color d).card := by
    have h := abundant d hd
    unfold pairCount at h
    omega
  have lower := sum_le_sum high
  have budget := bank_capacity S C color parent digit δ b cap signed
  have total : C.card*(2*(S.card+1))≤2*(b*S.card) := by simpa using lower.trans budget
  by_contra! count
  have h := Nat.mul_le_mul_right S.card count
  have cn := card_pos.mpr nonempty
  nlinarith only [total,h,cn]

end Erdos132.SignedColorCapacity

#print axioms Erdos132.SignedColorCapacity.ordered_eq_sum
#print axioms Erdos132.SignedColorCapacity.bank_capacity
#print axioms Erdos132.SignedColorCapacity.abundant_colors_lt
