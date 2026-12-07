module

public import OddEight
public import PositiveSeven
public import MaximumBasis
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The sharp positive fourteen-point upper threshold over the integers. -/
@[expose] public section
namespace JSP801.PositiveFourteen
open Finset

private theorem even_subset_sum (P : Finset ℤ) (hP : ∀ y ∈ P, y % 2 = 0) :
    P.sum id % 2 = 0 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    have ea := hP a (mem_insert_self a P)
    have ep := ih (fun y hy ↦ hP y (mem_insert_of_mem hy))
    rw [Finset.sum_insert ha]
    change (a + P.sum id) % 2 = 0
    omega

/-- Any odd integer extends every dissociated set of even integers. -/
theorem insert_odd {B : Finset ℤ} {x : ℤ}
    (hd : AddDissociated (B : Set ℤ)) (hB : ∀ y ∈ B, y % 2 = 0) (hx : x % 2 = 1) :
    AddDissociated ((insert x B : Finset ℤ) : Set ℤ) := by
  by_contra fail
  obtain ⟨P,Q,pB,qB,_,equation⟩ := JSP801.ternaryRep_of_dependent_insert hd fail
  have hp := even_subset_sum P (fun y hy ↦ hB y (pB hy))
  have hq := even_subset_sum Q (fun y hy ↦ hB y (qB hy))
  omega

theorem of_odd_member {A : Finset ℤ} (card : 14 ≤ A.card) (positive : ∀ a ∈ A, 0 < a)
    (odd_member : ∃ x ∈ A, x % 2 = 1) :
    ∃ B ⊆ A, B.card = 5 ∧ AddDissociated (B : Set ℤ) := by
  classical
  let O := A.filter fun y ↦ y % 2 = 1
  have OA : O ⊆ A := Finset.filter_subset _ _
  by_cases many : 8 ≤ O.card
  · obtain ⟨B,hB,hc,hd⟩ := OddEight.at_least_eight_positive_odds many
      (fun y hy ↦ positive _ (OA hy)) (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
    exact ⟨B,hB.trans OA,hc,hd⟩
  let E := A \ O
  have size := Finset.card_sdiff_add_card_eq_card OA
  have seven : 7 ≤ E.card := by dsimp [E]; omega
  have EA : E ⊆ A := Finset.sdiff_subset
  have evens (y) (hy : y ∈ E) : y % 2 = 0 := by
    obtain ⟨yin,yout⟩ := Finset.mem_sdiff.mp hy
    have h : y % 2 ≠ 1 := fun h ↦ yout (Finset.mem_filter.mpr ⟨yin,h⟩)
    omega
  obtain ⟨F,hF,hc,hd⟩ := PositiveSeven.at_least_seven_positive seven (fun y hy ↦ positive y (EA hy))
  obtain ⟨x,hxA,hx⟩ := odd_member
  have hxF : x ∉ F := fun h ↦ by have he := evens x (hF h); omega
  exact ⟨insert x F,Finset.insert_subset hxA (hF.trans EA),
    by rw [Finset.card_insert_of_notMem hxF,hc],insert_odd hd (fun y hy ↦ evens y (hF hy)) hx⟩

private theorem double_dissociated {B : Finset ℤ} (hd : AddDissociated (B : Set ℤ)) :
    AddDissociated ((B.image (fun y ↦ 2 * y) : Finset ℤ) : Set ℤ) := by
  classical
  intro u hu v hv heq
  obtain ⟨p,pB,rfl⟩ := Finset.subset_image_iff.mp (show u ⊆ B.image (fun y ↦ 2 * y) from hu)
  obtain ⟨q,qB,rfl⟩ := Finset.subset_image_iff.mp (show v ⊆ B.image (fun y ↦ 2 * y) from hv)
  have inj : Function.Injective (fun y : ℤ ↦ 2 * y) := by intro x y h; change 2*x=2*y at h; omega
  change (∑ y ∈ p.image (fun y ↦ 2 * y), y) = ∑ y ∈ q.image (fun y ↦ 2 * y), y at heq
  simp only [Finset.sum_image inj.injOn] at heq
  change (∑ y ∈ p, 2*y) = (∑ y ∈ q, 2*y) at heq
  rw [← Finset.mul_sum, ← Finset.mul_sum] at heq
  have equal : p = q := hd (Finset.coe_subset.mpr pB) (Finset.coe_subset.mpr qB) (by
    change (∑ y ∈ p, y) = ∑ y ∈ q, y
    omega)
  rw [equal]

/-- Every finite set of at least fourteen distinct positive integers has a
dissociated five-subset. Halving all even entries strictly lowers the bound. -/
theorem at_least_fourteen_positive {A : Finset ℤ} (card : 14 ≤ A.card)
    (positive : ∀ a ∈ A, 0 < a) :
    ∃ B ⊆ A, B.card = 5 ∧ AddDissociated (B : Set ℤ) := by
  classical
  suffices bound : ∀ n (S : Finset ℤ), 14 ≤ S.card → (∀ y ∈ S, 0 < y) →
      (∀ y ∈ S, y.toNat ≤ n) → ∃ B ⊆ S, B.card = 5 ∧ AddDissociated (B : Set ℤ) by
    exact bound (A.sup Int.toNat) A card positive (fun _ hy ↦ Finset.le_sup hy)
  intro n
  induction n with
  | zero =>
    intro S size pos upper
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have p := pos x hx
    have b := upper x hx
    omega
  | succ n ih =>
    intro S size pos upper
    by_cases odd_member : ∃ x ∈ S, x % 2 = 1
    · exact of_odd_member size pos odd_member
    have all_even (y) (hy : y ∈ S) : y % 2 = 0 := by
      have e : y % 2 ≠ 1 := fun h ↦ odd_member ⟨y,hy,h⟩
      omega
    let H := S.image fun y ↦ y / 2
    have same_card : H.card = S.card := Finset.card_image_of_injOn (by
      intro x hx y hy e
      have ex := all_even x hx
      have ey := all_even y hy
      change x / 2 = y / 2 at e
      omega)
    have hp (x) (h : x ∈ H) : 0 < x := by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      have p := pos y hy
      have e := all_even y hy
      omega
    have hmax (x) (h : x ∈ H) : x.toNat ≤ n := by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      have p := pos y hy
      have e := all_even y hy
      have b := upper y hy
      omega
    obtain ⟨C,hC,hc,hd⟩ := ih H (same_card ▸ size) hp hmax
    have double_inj : Function.Injective (fun y : ℤ ↦ 2 * y) := by intro x y e; change 2*x=2*y at e; omega
    refine ⟨C.image (fun y ↦ 2 * y),?_,(Finset.card_image_of_injective _ double_inj).trans hc,
      double_dissociated hd⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp (hC hy)
    have even := all_even t ht
    have eq : 2 * y = t := by omega
    exact eq ▸ ht

#print axioms at_least_fourteen_positive
end JSP801.PositiveFourteen
