import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.FiniteChange
universe u
variable {I : Type u}

def Near (x y : I → Bool) : Prop := ∃ F : Finset I, ∀ i ∉ F, x i = y i

def finiteChange (I : Type u) : Setoid (I → Bool) where
  r := Near
  iseqv := by
    classical
    refine ⟨fun _ => ⟨∅,fun _ _ => rfl⟩,?_,?_⟩
    · rintro a b ⟨F,h⟩
      exact ⟨F,fun i hi => (h i hi).symm⟩
    · rintro a b c ⟨F,h⟩ ⟨K,g⟩
      refine ⟨F ∪ K,?_⟩
      intro i hi
      have out := Finset.notMem_union.mp hi
      exact (h i out.1).trans (g i out.2)

noncomputable def base (x : I → Bool) : I → Bool := (Quotient.mk (finiteChange I) x).out

theorem near_base (x : I → Bool) : Near x (base x) :=
  @Quotient.exact _ (finiteChange I) _ _ (Quotient.out_eq _).symm

theorem base_eq {x y : I → Bool} (near : Near x y) : base x = base y :=
  congrArg Quotient.out (@Quotient.sound _ (finiteChange I) _ _ near)

noncomputable def window (x : I → Bool) : Finset I := (near_base x).choose

theorem off_window (x : I → Bool) (i : I) (hi : i ∉ window x) : x i = base x i :=
  (near_base x).choose_spec i hi

def bit (x : Bool) : ℤ := if x then 1 else 0

def change (F : Finset I) (x y : I → Bool) : ℤ := ∑ i ∈ F, (bit (y i) - bit (x i))

noncomputable def weight (x : I → Bool) : ℤ := change (window x) (base x) x

theorem enlarge {F T : Finset I} (sub : F ⊆ T) {x y : I → Bool}
    (agree : ∀ i ∉ F, x i = y i) : change F x y = change T x y := by
  unfold change
  apply Finset.sum_subset sub
  intro i _ hi
  rw [agree i hi, sub_self]

theorem relative_change (x y : I → Bool) (F : Finset I) (agree : ∀ i ∉ F, x i = y i) :
    weight y - weight x = change F x y := by
  classical
  let T := F ∪ window x ∪ window y
  have sf : F ⊆ T := fun i hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have sx : window x ⊆ T := fun i hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  have sy : window y ⊆ T := fun i hi => Finset.mem_union_right _ hi
  have eq := base_eq (show Near x y from ⟨F,agree⟩)
  unfold weight
  rw [enlarge sx (fun i hi => (off_window x i hi).symm),
    enlarge sy (fun i hi => (off_window y i hi).symm),enlarge sf agree,eq]
  unfold change
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  abel

theorem transition_counts (x y : I → Bool) (F : Finset I) :
    change F x y = ((F.filter fun i => x i = false ∧ y i = true).card : ℤ) -
      ((F.filter fun i => x i = true ∧ y i = false).card : ℤ) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [change]
  | @insert i F hi ih =>
    have step : change (insert i F) x y = bit (y i) - bit (x i) + change F x y := by
      simp only [change,Finset.sum_insert hi]
    rw [step,ih]
    cases hx : x i <;> cases hy : y i <;> simp [Finset.filter_insert,hx,hy,hi,bit] <;> omega

theorem unequal_weights (x y : I → Bool) (F : Finset I) (agree : ∀ i ∉ F, x i = y i)
    (different : (F.filter fun i => x i = false ∧ y i = true).card ≠
      (F.filter fun i => x i = true ∧ y i = false).card) : weight x ≠ weight y := by
  have eq := (relative_change x y F agree).trans (transition_counts x y F)
  omega

end W868.FiniteChange

#print axioms W868.FiniteChange.near_base
#print axioms W868.FiniteChange.base_eq
#print axioms W868.FiniteChange.relative_change
#print axioms W868.FiniteChange.transition_counts
#print axioms W868.FiniteChange.unequal_weights
