import CanonicalOddDeck
import PuncturedPolygonCompletion

namespace Erdos132.CanonicalOddDeck
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)

private theorem degree_insert (S : Finset Plane) {x p : Plane} (xp : x≠p) (fresh : x∉S) (d : ℝ) :
    (neighbors (insert x S) p d).card=(neighbors S p d).card+(if dist p x=d then 1 else 0) := by
  classical
  have absent : x∉(S.erase p).filter (fun w => dist p w=d) :=
    fun h => fresh (mem_of_mem_erase (mem_filter.mp h).1)
  by_cases good : dist p x=d <;>
    simp [neighbors,erase_insert_of_ne xp,filter_insert,good,absent]

/-- In a regular candidate completion, one other old site witnesses the
missing-vertex hue. Thus that hue is realized in the actual configuration,
even before it is known that the actual replacement equals the missing site. -/
theorem forced_distance (A : Finset Plane) {v p x : Plane} (hv : v∈A) (hp : p∈A.erase v)
    (missing : x∉A.erase v)
    (uniform : ∀ d∈spectrum A,(neighbors A p d).card=2)
    (candidate : (neighbors (insert x (A.erase v)) p (dist p x)).card=2) :
    dist p v=dist p x := by
  classical
  have xp : x≠p := by
    intro eq
    subst x
    exact missing hp
  have before : (neighbors (A.erase v) p (dist p x)).card=1 := by
    rw [degree_insert _ xp missing,if_pos rfl] at candidate
    omega
  have positive : 0<(neighbors (A.erase v) p (dist p x)).card := by omega
  obtain ⟨q,hq⟩ := card_pos.mp positive
  obtain ⟨mem,edge⟩ := mem_filter.mp hq
  obtain ⟨qp,qs⟩ := mem_erase.mp mem
  have realized : dist p x∈spectrum A := mem_image.mpr ⟨(p,q),
    mem_offDiag.mpr ⟨mem_of_mem_erase hp,mem_of_mem_erase qs,qp.symm⟩,edge⟩
  have active := uniform (dist p x) realized
  have insertV := degree_insert (A.erase v) (mem_erase.mp hp).1.symm (notMem_erase v A) (dist p x)
  rw [insert_erase hv,before,active] at insertV
  by_contra miss
  rw [if_neg miss] at insertV
  omega

/-- Three original circular pins recover the actual missing vertex from
the canonical degree-two condition. No distance-spectrum identification
between the candidate regular polygon and the actual set is assumed. -/
theorem restore_three (A : Finset Plane) {v x a b c o : Plane} (hv : v∈A) (fresh : x∉A.erase v)
    (ha : a∈A.erase v) (hb : b∈A.erase v) (hc : c∈A.erase v)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (radiusB : dist a o=dist b o) (radiusC : dist a o=dist c o)
    (uniform : ∀ p∈A,∀ d∈spectrum A,(neighbors A p d).card=2)
    (candidate : ∀ p∈A.erase v,(neighbors (insert x (A.erase v)) p (dist p x)).card=2) :
    v=x := by
  let z := Complex.orthonormalBasisOneI.repr.symm
  have isom (u w : Plane) : dist (z u) (z w)=dist u w := z.isometry.dist_eq u w
  have pins (p : Plane) (hp : p∈A.erase v) : dist (z p) (z v)=dist (z p) (z x) := by
    rw [isom,isom]
    exact forced_distance A hv hp fresh (uniform p (mem_of_mem_erase hp)) (candidate p hp)
  apply z.injective
  apply PuncturedPolygonCompletion.three_circular_pins (o:=z o)
    (z.injective.ne ab) (z.injective.ne ac) (z.injective.ne bc)
    (by simpa only [isom] using radiusB) (by simpa only [isom] using radiusC)
    (pins a ha) (pins b hb) (pins c hc)

end Erdos132.CanonicalOddDeck
#print axioms Erdos132.CanonicalOddDeck.forced_distance
#print axioms Erdos132.CanonicalOddDeck.restore_three
