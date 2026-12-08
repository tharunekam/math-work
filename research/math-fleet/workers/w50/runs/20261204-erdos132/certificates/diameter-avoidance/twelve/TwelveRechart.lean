import TwelveCoreContext
import FieldCatalogueEmbedding

namespace Erdos132.TwelvePhysical
open Finset Erdos132.FieldTables
open Erdos132.FieldTables.CatalogueWord (Listed word decoded)
open Erdos132.FieldTables.Exceptional (enumerate renumber enumerate_at renumber_short renumber_top
  indexed_core maximal_of_size)
open Erdos132.Coverage (packed)
open Erdos132.Coverage.Catalogue (Id codes)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Erdos132.PatternRestriction (Colouring Embedding Realizable label)

theorem rechart_context {A : Finset Plane} {n₀ n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : Context A n₀ x R) (cap : ∀ C⊆A,avoids C (R 4) → C.card≤n)
    (g : Fin n ↪ Plane) (π : Equiv.Perm (Fin 4)) (inside : ∀ i,g i∈A)
    (safe : avoids (Finset.univ.map g) (R 4)) :
    Context A n (enumerate g (x 0)) (renumber R π) := by
  classical
  have sub : Finset.univ.map g⊆A := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact inside i
  refine ⟨c.size,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [indexed_core] using sub
  · intro i hi j hj neq same
    have h : g ⟨i,hi⟩=g ⟨j,hj⟩ :=
      (enumerate_at g (x 0) ⟨i,hi⟩).symm.trans (same.trans (enumerate_at g (x 0) ⟨j,hj⟩))
    exact neq (congrArg Fin.val (g.injective h))
  · rw [indexed_core,renumber_top]
    exact maximal_of_size cap (by simp) safe
  · intro i hi
    rcases lt_or_eq_of_le hi with h|rfl
    · rw [renumber_short R π ⟨i,h⟩]
      exact c.nonneg _ (π ⟨i,h⟩).isLt.le
    · rw [renumber_top]
      exact c.nonneg _ (by decide)
  · intro i h
    rw [renumber_short R π ⟨i,h⟩]
    exact c.positive _ (π ⟨i,h⟩).isLt
  · intro i j eq
    rw [renumber_short R π i,renumber_short R π j] at eq
    exact π.injective (c.injective eq)
  · intro i hi
    rw [renumber_short R π ⟨i,hi⟩,renumber_top]
    exact c.top _ (π ⟨i,hi⟩).isLt
  · intro u hu v hv uv
    obtain ⟨k,hk,dist⟩ := c.measured u hu v hv uv
    rcases lt_or_eq_of_le hk with h|rfl
    · let i : Fin 4 := π.symm ⟨k,h⟩
      refine ⟨i.val,i.isLt.le,?_⟩
      rw [renumber_short R π i]
      simpa [i] using dist
    · exact ⟨4,by decide,dist.trans (renumber_top R π).symm⟩
  · intro i hi
    rw [renumber_short R π ⟨i,hi⟩]
    exact c.popular _ (π ⟨i,hi⟩).isLt

theorem eliminate_embedding {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : Context A n x R) (largest : MaximumAvoiding A (physicalCore n x) (R 4))
    (d : Colouring n 4) (measured : ∀ i k : Fin n, i<k → dist (x i.val) (x k.val)=R (d i k).val)
    {j : Id} (listed : Listed n j) (e : Embedding (packed n (codes j)) d)
    (excluded : RootExcluded n (word n j)) : False := by
  classical
  let g : Fin n ↪ Plane := ⟨fun i => x (e.site i).val, by
    intro i k eq
    apply e.site.injective
    apply Fin.ext
    by_contra ne
    exact c.distinct _ (e.site i).isLt _ (e.site k).isLt ne eq⟩
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective e.colour
    ⟨e.colour.injective,Finite.surjective_of_injective e.colour.injective⟩
  have inside (i : Fin n) : g i∈A :=
    c.inSet (mem_physicalCore.mpr ⟨(e.site i).val,(e.site i).isLt,rfl⟩)
  have number (i k : Fin n) (ne : i≠k) :
      dist (x i.val) (x k.val)=R (label d i k).val := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa only [label,min_eq_left lt.le,max_eq_right lt.le] using measured i k lt
    · simpa only [label,min_eq_right gt.le,max_eq_left gt.le,dist_comm (x k.val) (x i.val)] using measured k i gt
  have value (i k : Fin n) (lt : i<k) : dist (g i) (g k)=R (π (colour (k:=4) (word n j) i k)).val := by
    have h := number (e.site i) (e.site k) (e.site.injective.ne lt.ne)
    rw [e.edges i k lt.ne] at h
    rw [decoded listed lt]
    change dist (x (e.site i).val) (x (e.site k).val)=R (e.colour (packed n (codes j) i k)).val
    simpa only [label,min_eq_left lt.le,max_eq_right lt.le] using h
  have safe : avoids (Finset.univ.map g) (R 4) := by
    intro u hu v hv uv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hv
    have ne : i≠k := fun eq => uv (congrArg g eq)
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [value i k lt]
      exact (c.top _ (π _).isLt).ne
    · rw [dist_comm,value k i gt]
      exact (c.top _ (π _).isLt).ne
  have cap (C : Finset Plane) (sub : C⊆A) (good : avoids C (R 4)) : C.card≤n :=
    (core_card c) ▸ largest.2.2 C sub good
  let y := enumerate g (x 0)
  let S := renumber R π
  have nc : Context A n y S := rechart_context c cap g π inside safe
  apply excluded A y S nc
  intro i k lt
  change sqDist (enumerate g (x 0) i.val) (enumerate g (x 0) k.val)=_
  rw [enumerate_at,enumerate_at]
  simp only [S,renumber_short,sqDist,value i k lt]

end Erdos132.TwelvePhysical
#print axioms Erdos132.TwelvePhysical.rechart_context
#print axioms Erdos132.TwelvePhysical.eliminate_embedding
