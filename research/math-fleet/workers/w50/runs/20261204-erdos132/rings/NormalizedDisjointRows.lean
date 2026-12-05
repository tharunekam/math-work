import CertifiedSectorWitness

namespace Erdos132.NormalizedDisjointRows

open Finset
open Erdos132.RegularChordOrder
open Erdos132.WeightedChordRows (internalRows crossRows axis)
open Erdos132.WeightedChordWitness (total Witnesses)
open Erdos132.CertifiedSectorWitness (positive_internal positive_cross)
open scoped Classical

private theorem at_unique {ι : Type*} [Fintype ι] (f : ι → ℝ) (inj : Function.Injective f)
    (weight : ι → ℕ) (j : ι) : (∑ i : ι, if f i=f j then weight i else 0)=weight j := by
  classical
  simp [inj.eq_iff]

theorem internal_cap {n : ℕ} {r : ℝ} (hn : 0<n) (hr : 0<r) (w : ℝ) :
    internalRows n r w ≤ n := by
  classical
  let f := fun i : Fin (n/2) => sqChord n 0 r r (i.val+1)
  let g := fun i : Fin (n/2) => if 2*(i.val+1)=n then n/2 else n
  change (∑ i, if f i=w then g i else 0) ≤ n
  by_cases hit : ∃ i, f i=w
  · obtain ⟨i,rfl⟩ := hit
    rw [at_unique _ (internal_strict hn hr).injective]
    dsimp only [g]
    split <;> omega
  · have miss (i) : f i≠w := fun eq => hit ⟨i,eq⟩
    simp [miss]

theorem internal_missing {n : ℕ} {r w : ℝ} (missing : w∉internalSpectrum n r) :
    internalRows n r w=0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  have bound := i.isLt
  have absent : sqChord n 0 r r (i.val+1) ≠ w := by
    intro eq
    exact missing (mem_image.mpr ⟨i.val+1,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,eq⟩)
  simp [absent]

theorem cross_missing {n m p : ℕ} {r s w : ℝ} (hn : 2≤n) (hp : p≤1)
    (missing : w∉crossSpectrum n p r s) : crossRows n m p r s w=0 := by
  classical
  rw [cross_image hn hp] at missing
  apply Finset.sum_eq_zero
  intro i _
  have absent : sqChord n p r s i.val ≠ w := fun eq => missing (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  simp [absent]

/-- At each specified parity independently, if the cross list misses both internal
lists, its first row and the first outer internal row are distinct bounded weights. -/
theorem two_witnesses {n m p : ℕ} (hn : 2≤n) (hm : 0<m) (orders : m≤n) (hp : p≤1)
    {r : ℝ} (hr : 0<r) (neq : r≠1)
    (separate : Disjoint (crossSpectrum n p r 1) (internalSpectrum n r ∪ internalSpectrum m 1)) :
    Witnesses 2 (n+m) (total n m p r) := by
  classical
  let i : Fin (n/2) := ⟨0,by omega⟩
  let j : Fin (count n p) := ⟨0,by unfold count; omega⟩
  let u := sqChord n 0 r r (i.val+1)
  let v := sqChord n p r 1 j.val
  have hu : 0<u := positive_internal (by omega) (by decide : 0<1) (by omega) hr
  have hv : 0<v := positive_cross n p j.val hr neq
  have iu : u∈internalSpectrum n r := by
    rw [internal_image hn]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have cv : v∈crossSpectrum n p r 1 := by
    rw [cross_image hn hp]
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have nu : u∉crossSpectrum n p r 1 := fun h => disjoint_left.mp separate h (mem_union_left _ iu)
  have nv : v∉internalSpectrum n r ∪ internalSpectrum m 1 := disjoint_left.mp separate cv
  have uv : u≠v := by intro eq; exact nu (by simpa only [eq] using cv)
  have frequencyU : internalRows n r u = (if 2*(i.val+1)=n then n/2 else n) :=
    at_unique _ (internal_strict (n:=n) (r:=r) (by omega) hr).injective _ i
  have frequencyV : crossRows n m p r 1 v = (if axis n p j.val then m else 2*m) :=
    at_unique _ (chord_strict (n:=n) (p:=p) (r:=r) (s:=1) (by omega) hp hr zero_lt_one).injective _ j
  have up : 1 ≤ total n m p r u ∧ total n m p r u ≤ n+m := by
    have capO := internal_cap (n:=n) (by omega) hr u
    have capI := internal_cap hm zero_lt_one u
    have positiveI : 1 ≤ internalRows n r u := by rw [frequencyU]; split <;> omega
    rw [total,cross_missing (m:=m) hn hp nu,Nat.add_zero]
    omega
  have vp : 1 ≤ total n m p r v ∧ total n m p r v ≤ n+m := by
    rw [total,internal_missing (fun h => nv (mem_union_left _ h)),
      internal_missing (fun h => nv (mem_union_right _ h)),frequencyV]
    split <;> omega
  refine ⟨{u,v},by simp [uv],?_⟩
  intro w hw
  rcases mem_insert.mp hw with eq|one
  · subst w
    exact ⟨hu,up⟩
  · have eq := mem_singleton.mp one
    subst w
    exact ⟨hv,vp⟩

end Erdos132.NormalizedDisjointRows
#print axioms Erdos132.NormalizedDisjointRows.internal_cap
#print axioms Erdos132.NormalizedDisjointRows.internal_missing
#print axioms Erdos132.NormalizedDisjointRows.cross_missing
#print axioms Erdos132.NormalizedDisjointRows.two_witnesses
