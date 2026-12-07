import FleetHelpers.FinsetPhysicalModel
import Mathlib.Logic.Equiv.Fin.Basic
import FleetHelpers.RelabelFiniteFamily

namespace FleetHelpers.InducedOrdinaryPairCover
open Finset
open FleetHelpers.FinsetPhysicalModel
open FleetHelpers.RelabelFiniteFamily

variable {V : Type*} [DecidableEq V]

theorem pairInTenSet (F : Finset (Finset V)) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (uniform : F.IsUniform 3) (S : Finset V) (ten : S.card=10)
    (large : 73≤(F.filter (fun T => T⊆S)).card)
    (a b : V) (ha : a∈S) (hb : b∈S) (distinct : a≠b) :
    ∃ T∈F, T⊆S ∧ a∈T ∧ b∈T := by
  classical
  let e : Fin 10 ≃ S := (Fintype.equivFinOfCardEq (by simpa using ten : Fintype.card S=10)).symm
  let f : Fin 10 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (fun v => v∈S))
  have range (v : V) : v∈S ↔ ∃ i, f i=v := by
    constructor
    · intro hv
      exact ⟨e.symm ⟨v,hv⟩,congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  have exactSet := mapped f F S uniform range
  have card : (liftFamily f F).card=(F.filter (fun T => T⊆S)).card := by
    have c := congrArg Finset.card exactSet
    rw [card_image_of_injective _ (mapInjective f)] at c
    exact c
  obtain ⟨x,hx⟩ := (range a).mp ha
  obtain ⟨y,hy⟩ := (range b).mp hb
  have different : x≠y := fun z => distinct (hx.symm.trans ((congrArg f z).trans hy))
  have unif : (liftFamily f F).IsUniform 3 := fun q hq => (mem_powersetCard.mp (mem_filter.mp hq).1).2
  obtain ⟨q,hq,xa,yb⟩ := tenPointPairCover _ unif (safePull f F safe) (by omega) x y different
  have m : q.map f∈(liftFamily f F).image (fun T => T.map f) := mem_image.mpr ⟨_,hq,rfl⟩
  rw [exactSet] at m
  exact ⟨q.map f,(mem_filter.mp m).1,(mem_filter.mp m).2,
    mem_map.mpr ⟨x,xa,hx⟩,mem_map.mpr ⟨y,yb,hy⟩⟩

#print axioms pairInTenSet
end FleetHelpers.InducedOrdinaryPairCover
