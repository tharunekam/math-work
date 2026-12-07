import FieldCatalogueWords
import FieldExceptionalRechart
import FieldMaximumCore
import PatternRestriction

namespace Erdos132.FieldTables.CatalogueWord
open Finset
open Erdos132.Coverage (packed)
open Erdos132.Coverage.Catalogue (Id codes)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PatternRestriction (Colouring Embedding Realizable label)
open Erdos132.ReflectedPattern (colour)
open Erdos132.FieldTables.Exceptional (enumerate renumber enumerate_at renumber_short renumber_top)

theorem decoded {n : Nat} {j : Id} (listed : Listed n j) {i k : Fin n} (lt : i<k) :
    colour (k:=4) (word n j) i k=packed n (codes j) i k := by
  apply Fin.ext
  exact (of_decide_eq_true (correct listed) : ∀ i k : Fin n, i<k →
    ReflectedPattern.digit n (word n j) i.val k.val%4=(packed n (codes j) i k).val) i k lt

theorem core_card {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : ElevenCoreContext A n x R) : (physicalCore n x).card=n := by
  classical
  unfold physicalCore
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi k hk eq
  by_contra ne
  exact c.distinct i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk) ne eq

/-- This variant only assumes absence for globally maximum cores. It therefore
also covers residual word exclusions proved by replacing a diameter endpoint. -/
def GlobalRootExcluded (n w : Nat) : Prop :=
  ∀ (A : Finset Plane) (x : Nat → Plane) (R : Nat → ℝ), ElevenCoreContext A n x R →
    MaximumAvoiding A (physicalCore n x) (R 4) →
    (∀ i j : Fin n,i<j → sqDist (x i.val) (x j.val)=(R (colour (k:=4) w i j).val)^2) → False

theorem global_of_excluded {n w : Nat} (closed : RootExcluded n w) : GlobalRootExcluded n w :=
  fun A x R c _ measured => closed A x R c measured

theorem eliminate_embedding {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : ElevenCoreContext A n x R) (largest : MaximumAvoiding A (physicalCore n x) (R 4))
    (d : Colouring n 4) (measured : ∀ i k : Fin n, i<k → dist (x i.val) (x k.val)=R (d i k).val)
    {j : Id} (listed : Listed n j) (e : Embedding (packed n (codes j)) d)
    (excluded : GlobalRootExcluded n (word n j)) : False := by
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
  have nc : ElevenCoreContext A n y S := Exceptional.rechart_context c cap g π inside safe
  have global : MaximumAvoiding A (physicalCore n y) (S 4) := by
    rw [show S 4=R 4 from renumber_top R π]
    apply largest.replacement nc.inSet
    · simpa only [S,renumber_top] using nc.maximal.1
    · rw [core_card nc,core_card c]
  apply excluded A y S nc global
  intro i k lt
  change sqDist (enumerate g (x 0) i.val) (enumerate g (x 0) k.val)=_
  rw [enumerate_at,enumerate_at]
  simp only [S,renumber_short,sqDist,value i k lt]

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.decoded
#print axioms Erdos132.FieldTables.CatalogueWord.core_card
#print axioms Erdos132.FieldTables.CatalogueWord.global_of_excluded
#print axioms Erdos132.FieldTables.CatalogueWord.eliminate_embedding
