import MannBlocks

open Finset
open scoped BigOperators Classical

namespace Erdos132.Mann

private theorem regroup {I K : Type*} [Fintype I] [Field K] (x : I → K)
    (p c : ℕ) (v : K) (tags : Finset K) (covered : ∀ i,x i^p∈tags) :
    (∑ u ∈ tags, if u^c=v then (∑ i,if x i^p=u then x i else 0) else 0) =
      ∑ i, if x i^(p*c)=v then x i else 0 := by
  classical
  have move (u : K) :
      (if u^c=v then (∑ i,if x i^p=u then x i else 0) else 0) =
        ∑ i, if x i^p=u then (if u^c=v then x i else 0) else 0 := by
    by_cases test : u^c=v <;> simp [test]
  simp_rw [move]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (x i^p) (covered i)]
  · simp [pow_mul]
  · intro u _ ne
    exact if_neg ne.symm

/-- Coarsen a Mann power fiber by any further power. Each larger fiber
is a disjoint union of complete minimal-relation fibers. -/
theorem row_sums_multiple {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]
    {n : ℕ} (hn : 0<n) {z : K} (hz : IsPrimitiveRoot z n)
    (L : I → K) (R : J → K) (lr : ∀ i,L i^n=1) (rr : ∀ j,R j^n=1)
    (h : (∑ i,L i)=∑ j,R j) (t : ℕ) (count : Fintype.card I+Fintype.card J≤t)
    {e : ℕ} (dv : primeProduct t ∣ e) (v : K) :
    (∑ i,if L i^e=v then L i else 0) = ∑ j,if R j^e=v then R j else 0 := by
  classical
  obtain ⟨c,rfl⟩ := dv
  let tags := (univ.image (fun i => L i^primeProduct t)) ∪
    (univ.image (fun j => R j^primeProduct t))
  have a (i) : L i^primeProduct t∈tags :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have b (j) : R j^primeProduct t∈tags :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  rw [←regroup L _ c v tags a,←regroup R _ c v tags b]
  apply Finset.sum_congr rfl
  intro u _
  rw [row_sums hn hz L R lr rr h t count u]

end Erdos132.Mann

#print axioms Erdos132.Mann.row_sums_multiple
