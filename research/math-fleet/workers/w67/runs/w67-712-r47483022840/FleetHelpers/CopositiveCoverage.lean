import FleetHelpers.CopositiveSupport

noncomputable section
namespace FleetHelpers.CopositiveCoverage
open Finset CopositiveFaces CopositiveSupport
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- All minimally supported counterexamples are excluded on this subset. -/
def covered (M : Matrix I) (S : Finset I) :=
  ∀ x : I→ℝ,minimal M x→live x⊆S→False

theorem accepted {M : Matrix I} {S : Finset I} (ok : nonnegative M S) : covered M S := by
  intro x hm xs
  have active : supported S x := by
    intro i hi
    by_contra nz
    exact hi (xs (mem_filter.mpr ⟨mem_univ _,nz⟩))
  exact (not_lt_of_ge (ok x hm.1.1 active)) hm.1.2

theorem subset {M : Matrix I} {S T : Finset I} (st : S⊆T) (h : covered M T) :
    covered M S := fun x hm hs=>h x hm (hs.trans st)

/-- Membership of a pivot either removes it or simultaneously filters out all
of its incompatible neighbours. The two descendants have smaller supports. -/
theorem branch (M : Matrix I) (sym : ∀ i j,M i j=M j i) (diag : ∀ i,0<M i i)
    (S T : Finset I) (v : I)
    (gap : ∀ j∈S,j∉T→v≠j ∧ 0<M v j ∧ M v v*M j j≤(M v j)^2)
    (absent : covered M (S.erase v)) (present : covered M (S∩T)) : covered M S := by
  intro x hm xs
  by_cases hv : v∈live x
  · apply present x hm
    intro j hj
    refine mem_inter.mpr ⟨xs hj,?_⟩
    by_contra ht
    obtain ⟨ne,pos,forbidden⟩ := gap j (xs hj) ht
    have xp : 0<x v := lt_of_le_of_ne (hm.1.1 v) (Ne.symm (mem_filter.mp hv).2)
    have yp : 0<x j := lt_of_le_of_ne (hm.1.1 j) (Ne.symm (mem_filter.mp hj).2)
    exact (not_lt_of_ge forbidden) (compatible M sym diag hm ne xp yp pos)
  · apply absent x hm
    intro j hj
    exact mem_erase.mpr ⟨fun e=>hv (e ▸ hj),xs hj⟩

theorem conclude (M : Matrix I) (all : covered M univ) : nonnegative M univ := by
  intro x hx _
  by_contra! h
  obtain ⟨z,m⟩ := obtain_minimal M ⟨x,hx,h⟩
  exact all z m (subset_univ _)

theorem renamed_value (M : Matrix I) (p : Equiv.Perm I) (invariant : ∀ i j,M (p i) (p j)=M i j)
    (x : I→ℝ) : pair M (fun i=>x (p i)) (fun i=>x (p i))=pair M x x := by
  unfold pair row
  have inner (i : I) : (∑ j,M i j*x (p j))=∑ j,M (p i) j*x j := by
    calc
      (∑ j,M i j*x (p j)) = ∑ j,M (p i) (p j)*x (p j) := by simp only [invariant]
      _ = ∑ j,M (p i) j*x j := Equiv.sum_comp p (fun j=>M (p i) j*x j)
  simp only [inner]
  exact Equiv.sum_comp p (fun i=>x i*∑ j,M i j*x j)

theorem transport (M : Matrix I) (p : Equiv.Perm I) (invariant : ∀ i j,M (p i) (p j)=M i j)
    (S T : Finset I) (image : ∀ i,p i∈S→i∈T) (done : nonnegative M T) :
    nonnegative M S := by
  intro x xn xs
  have sup : supported T (fun i=>x (p i)) :=
    fun i hi=>xs (p i) (fun mem=>hi (image i mem))
  have h := done _ (fun i=>xn (p i)) sup
  rwa [renamed_value M p invariant] at h

end FleetHelpers.CopositiveCoverage
