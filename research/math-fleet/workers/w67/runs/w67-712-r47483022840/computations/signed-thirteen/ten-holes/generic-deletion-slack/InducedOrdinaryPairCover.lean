import FleetHelpers.FinsetPhysicalModel
import Mathlib.Logic.Equiv.Fin.Basic

namespace FleetHelpers.InducedOrdinaryPairCover
open Finset
open FleetHelpers.FinsetPhysicalModel

variable {V : Type*} [DecidableEq V]

def liftFamily (f : Fin 10 ↪ V) (F : Finset (Finset V)) : Finset (Finset (Fin 10)) :=
  (univ.powersetCard 3).filter (fun q => q.map f∈F)

def pull (f : Fin 10 ↪ V) (T : Finset V) : Finset (Fin 10) :=
  univ.filter (fun k => f k∈T)

theorem pullMap (f : Fin 10 ↪ V) {T : Finset V} (covered : ∀ v∈T, ∃ k, f k=v) :
    (pull f T).map f=T := by
  ext v
  constructor
  · intro hv
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp hk).2
  · intro hv
    obtain ⟨k,rfl⟩ := covered v hv
    exact mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

theorem mapped (f : Fin 10 ↪ V) (F : Finset (Finset V)) (S : Finset V)
    (uniform : F.IsUniform 3) (range : ∀ v, v∈S ↔ ∃ k, f k=v) :
    (liftFamily f F).image (fun T => T.map f)=F.filter (fun T => T⊆S) := by
  ext T
  constructor
  · intro entered
    obtain ⟨A,hA,rfl⟩ := mem_image.mp entered
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp hA).2,?_⟩
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hv
    exact (range _).mpr ⟨k,rfl⟩
  · intro entered
    have data := mem_filter.mp entered
    have same := pullMap f (fun v hv => (range _).mp (data.2 hv))
    have size : (pull f T).card=3 := by
      have eq := congrArg Finset.card same
      simpa [uniform T data.1] using eq
    have src : pull f T∈liftFamily f F := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,same.symm ▸ data.1⟩
    exact mem_image.mpr ⟨_,src,same⟩

theorem safePull (f : Fin 10 ↪ V) (F : Finset (Finset V)) (safe : ¬F.ContainsCompleteHypergraph 3 4) :
    ¬(liftFamily f F).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨Q,size,all⟩
  apply safe
  refine ⟨Q.map f,by simpa using size,?_⟩
  intro T hT
  have data := mem_powersetCard.mp hT
  have cover (v : V) (hv : v∈T) : ∃ k, f k=v := by
    obtain ⟨k,hk,eq⟩ := mem_map.mp (data.1 hv)
    exact ⟨k,eq⟩
  have same := pullMap f cover
  have three : (pull f T).card=3 := by
    have eq := congrArg Finset.card same
    simpa [data.2] using eq
  have sub : pull f T ⊆ Q := by
    intro i hi
    have image : f i∈Q.map f := data.1 (mem_filter.mp hi).2
    obtain ⟨k,hk,eq⟩ := mem_map.mp image
    exact f.injective eq ▸ hk
  have hx := all (mem_powersetCard.mpr ⟨sub,three⟩)
  exact same ▸ (mem_filter.mp hx).2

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
  have injective : Function.Injective (fun T : Finset (Fin 10) => T.map f) := by
    intro A B eq
    ext i
    constructor
    · intro hi
      have mem : f i∈A.map f := mem_map.mpr ⟨i,hi,rfl⟩
      rw [eq] at mem
      obtain ⟨j,hj,same⟩ := mem_map.mp mem
      exact f.injective same ▸ hj
    · intro hi
      have mem : f i∈B.map f := mem_map.mpr ⟨i,hi,rfl⟩
      rw [←eq] at mem
      obtain ⟨j,hj,same⟩ := mem_map.mp mem
      exact f.injective same ▸ hj
  have card : (liftFamily f F).card=(F.filter (fun T => T⊆S)).card := by
    have c := congrArg Finset.card exactSet
    rw [card_image_of_injective _ injective] at c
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

#print axioms pullMap
#print axioms mapped
#print axioms safePull
#print axioms pairInTenSet
end FleetHelpers.InducedOrdinaryPairCover
