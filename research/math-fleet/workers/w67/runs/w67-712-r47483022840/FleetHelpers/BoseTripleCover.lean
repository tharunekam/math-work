import Mathlib

namespace FleetHelpers.BoseTripleCover

open Finset

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

def vertical (a : A) : Finset (A × ZMod 3) :=
  (univ : Finset (ZMod 3)).image fun i => (a,i)

def sloping (half : A → A) (p : Finset A) (i : ZMod 3) : Finset (A × ZMod 3) :=
  insert (half (∑ x∈p,x),i+1) (p.image fun a => (a,i))

def blocks (half : A → A) : Finset (Finset (A × ZMod 3)) :=
  ((univ : Finset A).image vertical) ∪
    (((univ : Finset A).powersetCard 2 ×ˢ (univ : Finset (ZMod 3))).image
      fun h => sloping half h.1 h.2)

theorem count (half : A → A) : (blocks half).card ≤
    Fintype.card A + (Fintype.card A).choose 2 * 3 := by
  unfold blocks
  apply Finset.card_union_le.trans
  apply Nat.add_le_add
  · simpa using (Finset.card_image_le (s := (univ : Finset A)) (f := vertical))
  · have h := Finset.card_image_le
      (s := (univ : Finset A).powersetCard 2 ×ˢ (univ : Finset (ZMod 3)))
      (f := fun h => sloping half h.1 h.2)
    simpa [ZMod.card] using h

theorem uniform (half : A → A) (B : Finset (A × ZMod 3)) (h : B∈blocks half) : B.card=3 := by
  classical
  rcases Finset.mem_union.mp h with v | s
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp v
    unfold vertical
    rw [Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)]
    simp [ZMod.card]
  · obtain ⟨⟨p,i⟩,mem,rfl⟩ := Finset.mem_image.mp s
    have sz := (Finset.mem_powersetCard.mp (Finset.mem_product.mp mem).1).2
    have nz : i+1≠i := by fin_cases i <;> decide
    have missing : (half (∑ x∈p,x),i+1)∉p.image (fun a => (a,i)) := by
      rintro h
      obtain ⟨a,_,eq⟩ := Finset.mem_image.mp h
      exact nz (congrArg Prod.snd eq).symm
    unfold sloping
    rw [Finset.card_insert_of_notMem missing,
      Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq),sz]

private theorem sloping_mem (half : A → A) {a b : A} (ne : a≠b) (i : ZMod 3) :
    sloping half {a,b} i∈blocks half := by
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨({a,b},i),Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,rfl⟩
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [ne]⟩

private theorem consecutive (half : A → A) (undo : ∀ z,half (z+z)=z)
    (a z : A) (ne : a≠z) (i : ZMod 3) :
    ∃ B∈blocks half,(a,i)∈B ∧ (z,i+1)∈B := by
  let b := z+z-a
  have sum : a+b=z+z := by dsimp [b]; abel
  have ab : a≠b := by
    intro eq
    have h : a+a=z+z := by simpa only [← eq] using sum
    exact ne ((undo a).symm.trans ((congrArg half h).trans (undo z)))
  refine ⟨sloping half {a,b} i,sloping_mem half ab i,?_,?_⟩
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨a,by simp,rfl⟩
  · have hs : (∑ x∈({a,b} : Finset A),x)=a+b := by simp [ab]
    simp [sloping,hs,sum,undo]

theorem covers (half : A → A) (undo : ∀ z,half (z+z)=z) (x y : A × ZMod 3) :
    ∃ B∈blocks half,x∈B ∧ y∈B := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  by_cases same : a=b
  · subst b
    refine ⟨vertical a,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩),?_,?_⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have levels : i=j ∨ j=i+1 ∨ i=j+1 := by fin_cases i <;> fin_cases j <;> decide
  rcases levels with eq|eq|eq
  · subst j
    refine ⟨sloping half {a,b} i,sloping_mem half same i,?_,?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,by simp,rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,by simp,rfl⟩)
  · rw [eq]
    exact consecutive half undo a b same i
  · rw [eq]
    obtain ⟨B,h,u,v⟩ := consecutive half undo b a same.symm j
    exact ⟨B,h,v,u⟩

/-- Halving in a cyclic group of odd order, including the order-one case. -/
theorem odd_half (t : ℕ) (z : ZMod (2*t+1)) :
    ((t+1 : ℕ) : ZMod (2*t+1))*(z+z)=z := by
  have zero : ((2*t+1 : ℕ) : ZMod (2*t+1))=0 := ZMod.natCast_self _
  push_cast at zero ⊢
  calc
    _ = (2*(t : ZMod (2*t+1))+1)*z+z := by ring
    _ = z := by rw [zero,zero_mul,zero_add]

end FleetHelpers.BoseTripleCover
