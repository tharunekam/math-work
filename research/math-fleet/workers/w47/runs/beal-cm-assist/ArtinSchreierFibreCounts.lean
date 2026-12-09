import FreyEllipticQuotients
import Mathlib.GroupTheory.Index

namespace BealFiveThree.FreyEllipticQuotients

variable {K : Type*} [Field K] [CharP K 2]

def asHom : K →+ K where
  toFun := AS
  map_zero' := by simp [AS]
  map_add' := as_sum

theorem as_zero_iff (a : K) : AS a=0 ↔ a=0 ∨ a=1 := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have factor : AS a=a*(a+1) := by unfold AS; ring
  rw [factor, mul_eq_zero]
  constructor
  · rintro (ha | ha)
    · exact Or.inl ha
    · exact Or.inr (by linear_combination ha - h)
  · rintro (ha | ha)
    · exact Or.inl ha
    · exact Or.inr (by linear_combination ha + h)

theorem as_kernel_card : Nat.card (asHom (K:=K)).ker=2 := by
  let f : K →+ K := asHom
  let o : f.ker := ⟨1, (as_zero_iff (1:K)).2 (Or.inr rfl)⟩
  apply (Nat.card_eq_two_iff' (0 : f.ker)).2
  refine ⟨o, ?_, ?_⟩
  · intro eq
    exact one_ne_zero (congrArg Subtype.val eq)
  · intro x hx
    apply Subtype.ext
    change (x : K)=1
    rcases (as_zero_iff (x : K)).1 x.property with hz | ho
    · exact (hx (Subtype.ext hz)).elim
    · exact ho

theorem as_image_index_two [Finite K] : (asHom (K:=K)).range.index=2 := by
  rw [AddSubgroup.index_range, as_kernel_card]

noncomputable def rootCount [Fintype K] (a : K) : ℕ := by
  classical
  exact (Finset.univ.filter (fun z : K => AS z=a)).card

theorem roots_zero [Fintype K] : rootCount (0:K)=2 := by
  classical
  have pair : Finset.univ.filter (fun z : K => AS z=0) = {0,1} := by
    ext z
    simp [as_zero_iff]
  unfold rootCount
  rw [pair]
  simp

theorem roots_indicator [Fintype K] (a : K) :
    rootCount a = (by
      classical
      exact if a ∈ (asHom (K:=K)).range then 2 else 0) := by
  classical
  split_ifs with ha
  · have zero_mem : (0:K) ∈ Set.range (asHom (K:=K)) :=
      ⟨0, (asHom (K:=K)).map_zero⟩
    calc
      rootCount a = rootCount (0:K) :=
        AddMonoidHom.card_fiber_eq_of_mem_range (asHom (K:=K)) ha zero_mem
      _ = 2 := roots_zero
  · have empty : Finset.univ.filter (fun z : K => AS z=a) = ∅ := by
      ext z
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false] using (fun h : AS z=a => ha ⟨z,h⟩)
    unfold rootCount
    rw [empty, Finset.card_empty]

/-- Each regular fibre of the genus-two cover is counted from the three double
covers. This applies to every finite field in characteristic two. -/
theorem three_fibre_counts [Fintype K] (a b : K) :
    rootCount a * rootCount b + 2 = rootCount a + rootCount b + rootCount (a+b) := by
  classical
  have hab : a+b ∈ (asHom (K:=K)).range ↔
      (a ∈ (asHom (K:=K)).range ↔ b ∈ (asHom (K:=K)).range) :=
    AddSubgroup.add_mem_iff_of_index_two (as_image_index_two (K:=K))
  by_cases ha : a ∈ (asHom (K:=K)).range <;> by_cases hb : b ∈ (asHom (K:=K)).range <;>
    simp [roots_indicator, hab, ha, hb]

#print axioms as_kernel_card
#print axioms as_image_index_two
#print axioms roots_indicator
#print axioms three_fibre_counts
end BealFiveThree.FreyEllipticQuotients
