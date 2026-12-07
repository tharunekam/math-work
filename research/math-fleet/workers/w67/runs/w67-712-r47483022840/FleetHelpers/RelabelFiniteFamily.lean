import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Logic.Equiv.Basic

namespace FleetHelpers.RelabelFiniteFamily
open Finset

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

theorem mapInjective (f : Fin 10 ↪ V) : Function.Injective (fun T : Finset (Fin 10) => T.map f) := by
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

theorem orderPair (a b : Fin 10) (ab : a≠b) : ∃ e : Fin 10 ≃ Fin 10,e 0=a ∧ e 1=b := by
  let s := Equiv.swap (0 : Fin 10) a
  let x := s.symm b
  have s0 : s 0=a := Equiv.swap_apply_left _ _
  have sx : s x=b := s.apply_symm_apply b
  have x0 : x≠0 := fun h => ab (s0.symm.trans ((congrArg s h.symm).trans sx))
  let t := Equiv.swap (1 : Fin 10) x
  have t0 : t 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm x0)
  have t1 : t 1=x := Equiv.swap_apply_left _ _
  exact ⟨t.trans s,(congrArg s t0).trans s0,(congrArg s t1).trans sx⟩

#print axioms pullMap
#print axioms mapped
#print axioms safePull
#print axioms mapInjective
#print axioms orderPair
end FleetHelpers.RelabelFiniteFamily
