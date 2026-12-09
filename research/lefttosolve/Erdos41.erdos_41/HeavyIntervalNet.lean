module
prelude
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Real.Basic

@[expose] public section
namespace Erdos41.HeavyIntervalNet
open scoped BigOperators

abbrev Interval := Int × Int
def Inside (I : Interval) (x : Int) : Prop := I.1≤x ∧ x≤I.2
instance (I : Interval) (x : Int) : Decidable (Inside I x) :=
  inferInstanceAs (Decidable (I.1≤x ∧ x≤I.2))

def Separated (W : Finset Interval) : Prop :=
  ∀ I∈W,∀ J∈W,I≠J → ∀ x,Inside I x → ¬Inside J x

/-- Greedy right endpoints hit the whole finite family, with a disjoint
witness interval for every chosen endpoint. -/
theorem greedy (R : Finset Interval) (valid : ∀ I∈R,I.1≤I.2) :
    ∃ W⊆R,Separated W ∧ ∀ I∈R,∃ J∈W,Inside I J.2 := by
  suffices go : ∀ n : Nat,∀ R : Finset Interval,R.card=n → (∀ I∈R,I.1≤I.2) →
      ∃ W⊆R,Separated W ∧ ∀ I∈R,∃ J∈W,Inside I J.2 by
    exact go R.card R rfl valid
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R size well
    rcases R.eq_empty_or_nonempty with empty|existsInterval
    · subst R
      exact ⟨∅,by simp,by simp [Separated],by simp⟩
    obtain ⟨first,hf,minimal⟩ := R.exists_min_image Prod.snd existsInterval
    let rest := R.filter (fun J => first.2<J.1)
    have late {I : Interval} (hi : I∈rest) : I∈R ∧ first.2<I.1 := Finset.mem_filter.mp hi
    have rest_subset_erase : rest⊆R.erase first := by
      intro I hi
      obtain ⟨own,after⟩ := late hi
      refine Finset.mem_erase.mpr ⟨?_,own⟩
      intro eq
      subst I
      exact (not_lt_of_ge (well first hf)) after
    have smaller : rest.card<n := by
      rw [←size]
      exact lt_of_le_of_lt (Finset.card_le_card rest_subset_erase) (Finset.card_erase_lt_of_mem hf)
    obtain ⟨W,sub,disjoint,hit⟩ := ih rest.card smaller rest rfl
      (fun I hi => well I (late hi).1)
    have apart {I : Interval} (hi : I∈W) {x : Int} (left : Inside first x) (right : Inside I x) :
        False := by
      have a := (late (sub hi)).2
      have b := left.2
      have c := right.1
      omega
    refine ⟨insert first W,?_,?_,?_⟩
    · intro I hi
      rcases Finset.mem_insert.mp hi with rfl|mem
      · exact hf
      · exact (late (sub mem)).1
    · intro I hi J hj ne x p q
      rcases Finset.mem_insert.mp hi with rfl|wi <;> rcases Finset.mem_insert.mp hj with rfl|wj
      · exact ne rfl
      · exact apart wj p q
      · exact apart wi q p
      · exact disjoint I wi J wj ne x p q
    · intro I hi
      by_cases after : first.2<I.1
      · obtain ⟨J,mem,h⟩ := hit I (Finset.mem_filter.mpr ⟨hi,after⟩)
        exact ⟨J,Finset.mem_insert_of_mem mem,h⟩
      · exact ⟨first,Finset.mem_insert_self _ _,le_of_not_gt after,minimal I hi⟩

def mass (atoms : Finset Int) (w : Int → ℝ) (I : Interval) : ℝ :=
  ∑ x ∈ atoms,if Inside I x then w x else 0

theorem separated_mass (atoms : Finset Int) (w : Int → ℝ) (positive : ∀ x∈atoms,0≤w x)
    (W : Finset Interval) (sep : Separated W) :
    (∑ I ∈ W,mass atoms w I)≤∑ x ∈ atoms,w x := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hit : ∃ I∈W,Inside I x
  · obtain ⟨I,hi,contains⟩ := hit
    rw [Finset.sum_eq_single I]
    · simp [contains]
    · intro J hj ne
      exact if_neg (sep I hi J hj ne.symm x contains)
    · exact fun absent => False.elim (absent hi)
  · have off (I : Interval) (hi : I∈W) : ¬Inside I x := fun on => hit ⟨I,hi,on⟩
    have empty : (∑ I ∈ W,if Inside I x then w x else 0)=0 :=
      Finset.sum_eq_zero (fun I hi => if_neg (off I hi))
    rw [empty]
    exact positive x hx

theorem finite (atoms : Finset Int) (w : Int → ℝ) (positive : ∀ x∈atoms,0≤w x)
    (η : ℝ) (nonneg : 0≤η) (R : Finset Interval) (valid : ∀ I∈R,I.1≤I.2)
    (heavy : ∀ I∈R,η≤mass atoms w I) :
    ∃ T : Finset Int,(T.card:ℝ)*η≤(∑ x ∈ atoms,w x) ∧ ∀ I∈R,∃ t∈T,Inside I t := by
  obtain ⟨W,sub,sep,hit⟩ := greedy R valid
  let T := W.image Prod.snd
  have card : (T.card:ℝ)≤W.card := by
    exact Nat.cast_le.mpr (show T.card≤W.card from Finset.card_image_le)
  have lower : (W.card:ℝ)*η≤∑ I ∈ W,mass atoms w I := calc
    _ = ∑ _I ∈ W,η := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun I hi => heavy I (sub hi))
  refine ⟨T,((mul_le_mul_of_nonneg_right card nonneg).trans lower).trans
    (separated_mass atoms w positive W sep),?_⟩
  intro I hi
  obtain ⟨J,hj,inside⟩ := hit I hi
  exact ⟨J.2,Finset.mem_image.mpr ⟨J,hj,rfl⟩,inside⟩

end Erdos41.HeavyIntervalNet
#print axioms Erdos41.HeavyIntervalNet.greedy
#print axioms Erdos41.HeavyIntervalNet.separated_mass
#print axioms Erdos41.HeavyIntervalNet.finite
