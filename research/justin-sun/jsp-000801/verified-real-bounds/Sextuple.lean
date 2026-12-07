module

public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Relation normals on indexed signed labels imply dissociation of the
unoriented absolute-value set used in the eighteen-point certificates. -/
@[expose] public section
namespace JSP801
open Finset

/-- No nonzero {-1,0,1}-coefficient relation on an indexed family. -/
def SignedIndependent {ι : Type*} [Fintype ι] (f : ι → ℤ) : Prop :=
  ∀ c : ι → ℤ, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) →
    (∑ i, c i * f i) = 0 → ∀ i, c i = 0

theorem SignedIndependent.sum_injective {ι : Type*} [Fintype ι] {f : ι → ℤ}
    (ind : SignedIndependent f) {S T : Finset ι} (e : S.sum f = T.sum f) : S = T := by
  classical
  let c (i : ι) : ℤ := (if i ∈ S then 1 else 0) - (if i ∈ T then 1 else 0)
  have coeff (i) : c i = -1 ∨ c i = 0 ∨ c i = 1 := by
    dsimp [c]
    split_ifs <;> decide
  have vanish : ∑ i, c i * f i = 0 := by
    simp only [c,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_mem,
      Finset.univ_inter,e,sub_self]
  have hz := ind c coeff vanish
  ext i
  specialize hz i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [c]

theorem SignedIndependent.dissociated_image {ι : Type*} [Fintype ι] {f : ι → ℤ}
    (ind : SignedIndependent f) :
    AddDissociated ((univ.image f : Finset ℤ) : Set ℤ) ∧
      (univ.image f).card = Fintype.card ι := by
  classical
  have inj : Function.Injective f := by
    intro i j he
    have e : ({i} : Finset ι) = {j} := ind.sum_injective (by simpa using he)
    simpa using e
  refine ⟨?_,Finset.card_image_of_injective _ inj⟩
  intro X hX Y hY e
  obtain ⟨S,_,rfl⟩ := Finset.subset_image_iff.mp (show X ⊆ univ.image f from hX)
  obtain ⟨T,_,rfl⟩ := Finset.subset_image_iff.mp (show Y ⊆ univ.image f from hY)
  change ∑ x ∈ S.image f, x = ∑ x ∈ T.image f, x at e
  simp only [Finset.sum_image (fun _ _ _ _ h ↦ inj h)] at e
  exact congrArg (Finset.image f) (ind.sum_injective e)

theorem SignedIndependent.sign_mul {ι : Type*} [Fintype ι] {f s : ι → ℤ}
    (ind : SignedIndependent f) (sgn : ∀ i, s i = 1 ∨ s i = -1) :
    SignedIndependent (fun i ↦ s i * f i) := by
  intro c hc h i
  have newc (j) : c j*s j = -1 ∨ c j*s j = 0 ∨ c j*s j = 1 := by
    rcases hc j with h | h | h <;> rcases sgn j with g | g <;> rw [h,g] <;> decide
  have eq : (∑ j, c j * s j * f j) = 0 := by simpa only [mul_assoc] using h
  have hz := ind (fun j ↦ c j*s j) newc eq i
  rcases sgn i with hi | hi <;> simpa [hi] using hz

theorem SignedIndependent.dissociated_absolute_image {ι : Type*} [Fintype ι] {f : ι → ℤ}
    (ind : SignedIndependent f) :
    AddDissociated ((univ.image (fun i ↦ |f i|) : Finset ℤ) : Set ℤ) ∧
      (univ.image (fun i ↦ |f i|)).card = Fintype.card ι := by
  let s (i : ι) : ℤ := if f i < 0 then -1 else 1
  have sign (i) : s i = 1 ∨ s i = -1 := by dsimp [s]; split <;> simp
  have e : (fun i ↦ s i * f i) = (fun i ↦ |f i|) := by
    funext i
    dsimp [s]
    split
    · rename_i h
      simp [abs_of_neg h]
    · rename_i h
      simp [abs_of_nonneg (le_of_not_gt h)]
  exact e ▸ (ind.sign_mul sign).dissociated_image

#print axioms SignedIndependent.dissociated_absolute_image
end JSP801
