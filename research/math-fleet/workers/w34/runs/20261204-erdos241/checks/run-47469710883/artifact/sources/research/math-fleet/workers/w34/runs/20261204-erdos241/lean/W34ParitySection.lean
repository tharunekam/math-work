import W34TwoLabelConstraint
import W34QuotientCentroid

/-! # Indexing one label in every parity fiber -/

open scoped BigOperators

namespace W34ParitySection

open W34GroupSigned W34GraphMoments W34TwoLabelConstraint W34QuotientCentroid

variable {B C : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup C] [Fintype C] [DecidableEq C]

def π (l : C →+ ZMod 2) : (B × C) →+ B × ZMod 2 :=
  (AddMonoidHom.fst B C).prod (l.comp (AddMonoidHom.snd B C))

def pick (l : C →+ ZMod 2) (x y : B → C) (p : B × ZMod 2) : C :=
  if l (x p.1)=p.2 then x p.1 else y p.1

def sectionMap (l : C →+ ZMod 2) (x y : B → C) (p : B × ZMod 2) : B × C :=
  (p.1, pick l x y p)

theorem two_cases (x y r : ZMod 2) (h : x≠y) : x=r ∨ y=r := by
  fin_cases x <;> fin_cases y <;> fin_cases r <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact (h rfl).elim

omit [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
theorem left_inverse (l : C →+ ZMod 2) (x y : B → C) (hxy : ∀ i, l (x i) ≠ l (y i))
    (p : B × ZMod 2) : π l (sectionMap l x y p)=p := by
  apply Prod.ext
  · rfl
  · change l (if l (x p.1)=p.2 then x p.1 else y p.1)=p.2
    split_ifs with h
    · exact h
    · exact (two_cases _ _ _ (hxy p.1)).resolve_left h

omit [AddCommGroup B] [Fintype C] in
theorem image_section (l : C →+ ZMod 2) (x y : B → C) (hxy : ∀ i, l (x i) ≠ l (y i)) :
    twoLabels x y=Finset.univ.image (sectionMap l x y) := by
  classical
  ext p
  rcases p with ⟨i,c⟩
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with hx | hy
    · have h : c=x i := (mem_labels_iff x (i,c)).mp hx
      exact Finset.mem_image.mpr ⟨(i,l (x i)),Finset.mem_univ _,by simp [sectionMap,pick,h]⟩
    · have h : c=y i := (mem_labels_iff y (i,c)).mp hy
      exact Finset.mem_image.mpr ⟨(i,l (y i)),Finset.mem_univ _,by simp [sectionMap,pick,h,hxy i]⟩
  · intro hp
    obtain ⟨r,_,he⟩ := Finset.mem_image.mp hp
    rw [← he]
    by_cases h : l (x r.1)=r.2
    · exact Finset.mem_union_left _ ((mem_labels_iff x _).mpr (by simp [sectionMap,pick,h]))
    · exact Finset.mem_union_right _ ((mem_labels_iff y _).mpr (by simp [sectionMap,pick,h]))

omit [DecidableEq C] in
theorem sum_fiber (l : C →+ ZMod 2) (b : B) (e : ZMod 2) :
    (∑ g : B × C, fiberWeight (π l) (AddMonoidHom.snd B C) (b,e) g) =
      ∑ c : C, if l c=e then c else 0 := by
  classical
  calc
    _ = ∑ i : B, ∑ c : C, if (i,l c)=(b,e) then c else 0 := Fintype.sum_prod_type _
    _ = ∑ i : B, if i=b then ∑ c : C, if l c=e then c else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i=b <;> simp [h]
    _ = _ := by simp

end W34ParitySection
