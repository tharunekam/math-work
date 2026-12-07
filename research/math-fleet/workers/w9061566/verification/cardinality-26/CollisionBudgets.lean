import Mathlib

/-! Collision budgets for a prefix of any 26-point additive basis through 328. -/

open Finset

namespace Erdos28.PrefixBudget

def pairFin (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ T).filter (fun p => p.1 ≤ p.2)

def value (p : ℕ × ℕ) : ℕ := p.1+p.2

def sums (T : Finset ℕ) : Finset ℕ := (pairFin T).image value

def oddPair (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (pairFin T).filter (fun p => value p % 2 = 1)

def oddSums (T : Finset ℕ) : Finset ℕ := (oddPair T).image value

/-- Every target missing from the small image needs an unused input in the larger
domain. This also charges already-used inputs whose outputs lie outside U. -/
theorem image_budget {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (A B : Finset α) (U : Finset β)
    (inside : A ⊆ B) (covered : U ⊆ B.image f) :
    A.card + U.card ≤ B.card + (A.image f ∩ U).card := by
  classical
  have hi : U ⊆ (A.image f ∩ U) ∪ ((B \ A).image f) := by
    intro y hy
    by_cases h : y ∈ A.image f
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,hy⟩)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (covered hy)
      have hn : x ∉ A := fun hxa => h (Finset.mem_image.mpr ⟨x,hxa,rfl⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩,rfl⟩)
  have bound := (Finset.card_le_card hi).trans (Finset.card_union_le _ _)
  have size := Finset.card_sdiff_add_card_eq_card inside
  have rest : ((B \ A).image f).card ≤ (B \ A).card := Finset.card_image_le
  omega

theorem total_pair_bound (T : Finset ℕ) :
    (pairFin T).card ≤ Nat.choose (T.card+1) 2 := by
  classical
  let ordered : Sym2 ℕ → ℕ × ℕ :=
    Sym2.lift ⟨fun x y => (min x y,max x y),by
      intro x y
      change (min x y,max x y) = (min y x,max y x)
      rw [min_comm x y,max_comm x y]⟩
  have hi : pairFin T ⊆ T.sym2.image ordered := by
    intro ⟨x,y⟩ hp
    obtain ⟨hm,hxy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    change x ≤ y at hxy
    refine Finset.mem_image.mpr ⟨Sym2.mk x y,Finset.mk_mem_sym2_iff.mpr ⟨hx,hy⟩,?_⟩
    simp [ordered,min_eq_left hxy,max_eq_right hxy]
  simpa only [Finset.card_sym2] using (Finset.card_le_card hi).trans Finset.card_image_le

theorem four_mul_odd_pairs_le (T : Finset ℕ) :
    4*(oddPair T).card ≤ T.card^2 := by
  classical
  let E := T.filter (fun a => a%2=0)
  let O := T.filter (fun a => ¬ a%2=0)
  let ordered (p : ℕ × ℕ) := (min p.1 p.2,max p.1 p.2)
  have hi : oddPair T ⊆ (E ×ˢ O).image ordered := by
    intro ⟨x,y⟩ hp
    obtain ⟨hp,ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,hxy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    change x ≤ y at hxy
    change (x+y)%2=1 at ho
    by_cases he : x%2=0
    · refine Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hx,he⟩,Finset.mem_filter.mpr ⟨hy,by omega⟩⟩,?_⟩
      exact Prod.ext (min_eq_left hxy) (max_eq_right hxy)
    · refine Finset.mem_image.mpr ⟨(y,x),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hy,by omega⟩,Finset.mem_filter.mpr ⟨hx,he⟩⟩,?_⟩
      exact Prod.ext (min_eq_right hxy) (max_eq_left hxy)
  have ho := (Finset.card_le_card hi).trans Finset.card_image_le
  rw [Finset.card_product] at ho
  have hp : E.card + O.card = T.card := Finset.card_filter_add_card_filter_not _
  have amgm (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
    have hz : 4*((x:ℤ)*y) ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    exact_mod_cast hz
  rw [←hp]
  exact (Nat.mul_le_mul_left 4 ho).trans (amgm _ _)

private theorem pair_mono {P T : Finset ℕ} (h : P ⊆ T) : pairFin P ⊆ pairFin T := by
  intro p hp
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h hx,h hy⟩,he⟩

private theorem sum_mem (T : Finset ℕ) {n : ℕ}
    (cov : ∃ x ∈ T, ∃ y ∈ T, x+y=n) : n ∈ sums T := by
  obtain ⟨x,hx,y,hy,hs⟩ := cov
  by_cases h : x≤y
  · exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx,hy⟩,h⟩,hs⟩
  · exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hy,hx⟩,by change y≤x; omega⟩,by change y+x=n; omega⟩

/-- The total and odd collision budgets used by the bounded prefix search.
They require no restriction on representation multiplicity. -/
theorem collision_budgets_26 (P T : Finset ℕ) (sub : P ⊆ T) (hk : T.card=26)
    (cov : ∀ n ≤ 328, ∃ a ∈ T, ∃ b ∈ T, a+b=n) :
    (pairFin P).card - (sums P).card ≤ 22 ∧
    (oddPair P).card - (oddSums P).card ≤ 5 := by
  classical
  have ht : Finset.Iic 328 ⊆ sums T := fun n hn => sum_mem T (cov n (Finset.mem_Iic.mp hn))
  have a := image_budget value _ _ _ (pair_mono sub) ht
  have interA : ((pairFin P).image value ∩ Finset.Iic 328).card ≤ (sums P).card :=
    Finset.card_le_card Finset.inter_subset_left
  have pt := total_pair_bound T
  rw [hk] at pt
  change _ ≤ Nat.choose 27 2 at pt
  rw [show Nat.choose 27 2 = 351 by decide] at pt
  rw [Nat.card_Iic] at a
  let U := (Finset.range 164).image (fun j : ℕ => 2*j+1)
  have hu : U.card=164 := by
    rw [show U.card=(Finset.range 164).card from
      Finset.card_image_of_injective _ (fun x y (eq : 2*x+1=2*y+1) => by omega)]
    simp
  have hoc : U ⊆ oddSums T := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    have hj' := Finset.mem_range.mp hj
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (sum_mem T (cov (2*j+1) (by omega)))
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,by rw [he]; omega⟩,he⟩
  have om : oddPair P ⊆ oddPair T := by
    intro p hp
    obtain ⟨hp,hh⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨pair_mono sub hp,hh⟩
  have b := image_budget value _ _ _ om hoc
  have interB : ((oddPair P).image value ∩ U).card ≤ (oddSums P).card :=
    Finset.card_le_card Finset.inter_subset_left
  rw [hu] at b
  have po := four_mul_odd_pairs_le T
  rw [hk] at po
  norm_num at po
  constructor <;> omega

end Erdos28.PrefixBudget

#print axioms Erdos28.PrefixBudget.image_budget
#print axioms Erdos28.PrefixBudget.collision_budgets_26
