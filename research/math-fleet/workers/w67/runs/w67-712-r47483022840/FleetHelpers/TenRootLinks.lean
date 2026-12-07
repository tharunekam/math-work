import FleetHelpers.PrescribedCodegreeTen
import Mathlib

namespace FleetHelpers.TenRootLinks
open Finset
open FleetHelpers.PrescribedCodegreeTen
open FleetHelpers.PairStarRestoration

def shift : Fin 8 ↪ Fin 10 := ⟨fun i => ⟨i.val+2,by omega⟩,fun _ _ h => Fin.ext (by have z := congrArg Fin.val h; dsimp at z; omega)⟩
def old (T : Finset (Fin 8)) := T.map shift
def one (a : Fin 10) (P : Finset (Fin 8)) := insert a (P.map shift)
def pair (v : Fin 8) : Finset (Fin 10) := {0,1,shift v}
def e3 := (univ : Finset (Fin 8)).powersetCard 3
def e2 := (univ : Finset (Fin 8)).powersetCard 2
def core (F : Family) := e3.filter (fun T => old T∈F)
def link (F : Family) (a : Fin 10) := e2.filter (fun P => one a P∈F)
def starSet (F : Family) := (univ : Finset (Fin 8)).filter (fun v => pair v∈F)
def E := e3.image old
def L := e2.image (one 0)
def R := e2.image (one 1)
def S := (univ : Finset (Fin 8)).image pair

set_option maxRecDepth 100000
set_option maxHeartbeats 120000000

theorem partitionGeometry : ((E∪L)∪R)∪S=(univ : Finset (Fin 10)).powersetCard 3 ∧
    Disjoint E L ∧ Disjoint (E∪L) R ∧ Disjoint ((E∪L)∪R) S ∧
    (∀ T∈(univ : Finset (Fin 10)).powersetCard 3,T∈S ↔ 0∈T ∧ 1∈T) := by decide +kernel

theorem slots : (∀ X∈e3,∀ Y∈e3,old X=old Y → X=Y) ∧
    (∀ X∈e2,∀ Y∈e2,one 0 X=one 0 Y → X=Y) ∧
    (∀ X∈e2,∀ Y∈e2,one 1 X=one 1 Y → X=Y) ∧
    (∀ x y : Fin 8,pair x=pair y → x=y) := by decide +kernel

theorem counted {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (f : α → β) (F : Finset β) (inj : Set.InjOn f A) :
    (A.filter (fun x => f x∈F)).card=(F ∩ A.image f).card := by
  have eq : (A.filter (fun x => f x∈F)).image f=F ∩ A.image f := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨(mem_filter.mp hx).2,mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩⟩
    · rintro hy
      obtain ⟨hF,src⟩ := mem_inter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp src
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hF⟩,rfl⟩
  have h := congrArg Finset.card eq
  rwa [card_image_of_injOn (fun x hx y hy h => inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)] at h

theorem hitUnion {α : Type*} [DecidableEq α] (F A B : Finset α) (dis : Disjoint A B) :
    (F∩(A∪B)).card=(F∩A).card+(F∩B).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro x ha hb
  exact Finset.disjoint_left.mp dis (mem_inter.mp ha).2 (mem_inter.mp hb).2

private theorem starCardRaw (F : Family) : (starSet F).card=(F∩S).card :=
  counted _ pair F (fun x _ y _ => slots.2.2.2 x y)

theorem starCard (F : Family) (u : F.IsUniform 3) : (starSet F).card=(coedges F 0 1).card := by
  rw [starCardRaw]
  congr 1
  ext T
  by_cases hT : T∈F
  · have allowed : T∈(univ : Finset (Fin 10)).powersetCard 3 := mem_powersetCard.mpr ⟨subset_univ _,u T hT⟩
    simp [coedges,hT,partitionGeometry.2.2.2.2 T allowed]
  · simp [coedges,hT]

theorem decomposition (F : Family) (u : F.IsUniform 3) :
    F.card=(core F).card+(link F 0).card+(link F 1).card+(starSet F).card := by
  have cap : F⊆(univ : Finset (Fin 10)).powersetCard 3 :=
    fun T hT => mem_powersetCard.mpr ⟨subset_univ _,u T hT⟩
  have inter : F∩(((E∪L)∪R)∪S)=F := by rw [partitionGeometry.1]; exact inter_eq_left.mpr cap
  have c : (core F).card=(F∩E).card := counted _ old F (fun x hx y hy => slots.1 x hx y hy)
  have l : (link F 0).card=(F∩L).card := counted _ _ F (fun x hx y hy => slots.2.1 x hx y hy)
  have r : (link F 1).card=(F∩R).card := counted _ _ F (fun x hx y hy => slots.2.2.1 x hx y hy)
  have z := congrArg Finset.card inter
  rw [hitUnion _ _ _ partitionGeometry.2.2.2.1,hitUnion _ _ _ partitionGeometry.2.2.1,
    hitUnion _ _ _ partitionGeometry.2.1] at z
  rw [c,l,r,starCardRaw]
  exact z.symm

theorem uniformCore (F : Family) : (core F).IsUniform 3 := fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2

theorem oldGeometry : ∀ Q∈(univ : Finset (Fin 8)).powersetCard 4,
    (old Q).card=4 ∧ (old Q).powersetCard 3=(Q.powersetCard 3).image old := by decide +kernel

theorem safeCore (F : Family) (safe : ¬F.ContainsCompleteHypergraph 3 4) :
    ¬(core F).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨Q,size,all⟩
  have g := oldGeometry Q (mem_powersetCard.mpr ⟨subset_univ _,size⟩)
  apply safe
  refine ⟨old Q,g.1,?_⟩
  intro T hT
  rw [g.2] at hT
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hT
  exact (mem_filter.mp (all hX)).2

def dblQ (x y : Fin 8) : Finset (Fin 10) := {0,1,shift x,shift y}
def oneQ (a : Fin 10) (w x y : Fin 8) := one a {w,x,y}

theorem pairFaces : ∀ x y : Fin 8, x≠y →
    (dblQ x y).card=4 ∧ (dblQ x y).powersetCard 3={pair x,pair y,one 0 {x,y},one 1 {x,y}} := by decide +kernel

theorem singleFaces : ∀ a∈({0,1} : Finset (Fin 10)),∀ w x y : Fin 8,w≠x → w≠y → x≠y →
    (oneQ a w x y).card=4 ∧
    (oneQ a w x y).powersetCard 3={old {w,x,y},one a {w,x},one a {w,y},one a {x,y}} := by decide +kernel

theorem exclusive (F : Family) (safe : ¬F.ContainsCompleteHypergraph 3 4) {x y : Fin 8}
    (hx : x∈starSet F) (hy : y∈starSet F) (xy : x≠y) : {x,y}∉link F 0 ∨ {x,y}∉link F 1 := by
  by_contra! both
  obtain ⟨n,faces⟩ := pairFaces x y xy
  apply safe
  refine ⟨dblQ x y,n,?_⟩
  rw [faces]
  intro T hT
  simp only [mem_insert,mem_singleton] at hT
  rcases hT with rfl|rfl|rfl|rfl
  · exact (mem_filter.mp hx).2
  · exact (mem_filter.mp hy).2
  · exact (mem_filter.mp both.1).2
  · exact (mem_filter.mp both.2).2

theorem oldObstruction (F : Family) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    {a : Fin 10} (ha : a∈({0,1} : Finset (Fin 10))) {w x y : Fin 8}
    (wx : w≠x) (wy : w≠y) (xy : x≠y) (oldEdge : {w,x,y}∈core F)
    (oneX : {w,x}∈link F a) (oneY : {w,y}∈link F a) : {x,y}∉link F a := by
  intro pairXY
  have g := singleFaces a ha w x y wx wy xy
  apply safe
  refine ⟨oneQ a w x y,g.1,?_⟩
  rw [g.2]
  intro T hT
  simp only [mem_insert,mem_singleton] at hT
  rcases hT with rfl|rfl|rfl|rfl
  · exact (mem_filter.mp oldEdge).2
  · exact (mem_filter.mp oneX).2
  · exact (mem_filter.mp oneY).2
  · exact (mem_filter.mp pairXY).2

#print axioms starCard
#print axioms decomposition
#print axioms safeCore
#print axioms exclusive
#print axioms oldObstruction
end FleetHelpers.TenRootLinks
