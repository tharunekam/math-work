import TransfiniteSelection
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Combinatorics.SimpleGraph.Clique
import FormalConjectures.ErdosProblems.«601»

/-! The ray partition property at infinite initial ordinals. -/

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph
open scoped Cardinal

universe u

/-- Strictly fewer than κ finite sets do not cover a set of infinite cardinality κ.
The index cardinal need not have uncountable cofinality. -/
theorem outside_finite_family {I V : Type u} (hinf : ℵ₀ ≤ #V) (hsize : #I < #V)
    (B : I → Finset V) : ∃ x : V, ∀ i, x ∉ B i := by
  classical
  let U : Set V := ⋃ i, (B i : Set V)
  by_contra! h
  have eqU : U = Set.univ := Set.eq_univ_of_forall (fun x => by
    obtain ⟨j, hj⟩ := h x
    exact Set.mem_iUnion.2 ⟨j, hj⟩)
  have cardU : #U = #V := by simp [eqU]
  by_cases hf : #I < ℵ₀
  · letI : Finite I := Cardinal.lt_aleph0_iff_finite.mp hf
    have hfin : U.Finite := Set.finite_iUnion (fun i => (B i).finite_toSet)
    letI : Finite U := hfin
    exact (not_lt_of_ge hinf) (cardU ▸ Cardinal.lt_aleph0_of_finite U)
  · have unbound : (⨆ i : I, #((B i : Set V))) ≤ ℵ₀ :=
      ciSup_le' (fun i => (Cardinal.finset_card_lt_aleph0 (B i)).le)
    have hu : #U ≤ #I := calc
      #U ≤ #I * ⨆ i : I, #((B i : Set V)) := Cardinal.mk_iUnion_le _
      _ ≤ #I * ℵ₀ := by gcongr
      _ ≤ max (#I) ℵ₀ := Cardinal.mul_le_max_of_aleph0_le_left (le_of_not_gt hf)
      _ = #I := max_eq_left (le_of_not_gt hf)
    exact hsize.not_ge (cardU ▸ hu)

/-- The initial-ordinal case is valid at singular as well as regular infinite cardinals. -/
theorem at_initial_ordinal (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) :
    Erdos601.HasPathOrIndepSetOfType c.ord := by
  classical
  intro G
  by_cases hr : HasRay G
  · exact Or.inl hr
  right
  have hsize : #(c.ord.ToType) = c := by simp
  have hav : CanAvoidFiniteBlocks c.ord.ToType c.ord.ToType := by
    intro i B
    apply outside_finite_family (hsize.symm ▸ hc) _ B
    rw [hsize]
    exact Cardinal.mk_Iio_toType_ord_lt i
  obtain ⟨f, hinj, hfree⟩ := independent_family_of_avoidance G hr hav
  refine ⟨Set.range f, (isIndepSet_iff G).2 ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_trichotomy i j with h | h | h
    · exact hfree i j h
    · exact (hne (congrArg f h)).elim
    · exact fun ha => hfree j i h ha.symm
  · exact (Ordinal.type_set_le _).trans (Ordinal.type_toType _).le
  · apply Cardinal.ord_le.mpr
    change c ≤ #(Set.range f)
    have he : #(Set.range f) = #(c.ord.ToType) := by
      simpa using Cardinal.mk_range_eq_of_injective hinj
    exact (he.trans hsize).symm.le

end OrdinalRay

#print axioms OrdinalRay.outside_finite_family
#print axioms OrdinalRay.at_initial_ordinal
