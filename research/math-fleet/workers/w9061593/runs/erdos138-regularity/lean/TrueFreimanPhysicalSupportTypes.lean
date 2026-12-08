import SharedDomainFreimanContextVectors

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical

noncomputable def originalContextDomain {I G : Type*} [DecidableEq I] [Fintype G] [DecidableEq G]
    (S : Finset (I→G)) (u : I→G) (i : I) : Finset G := by
  classical
  exact univ.filter (fun z => Function.update u i z∈S)

theorem mem_originalContextDomain {I G : Type*} [DecidableEq I] [Fintype G] [DecidableEq G]
    (S : Finset (I→G)) (u : I→G) (i : I) (z : G) :
    z∈originalContextDomain S u i ↔ Function.update u i z∈S := by
  classical
  simp [originalContextDomain]

/-- The vector stores an independent genuine value for every row having
this particular physical support. Other vector coordinates are zero. -/
noncomputable def actualContextTypeVector {I G K : Type*} [DecidableEq I] [Fintype G] [DecidableEq G]
    [Zero K] (S : Finset (I→G)) (g : (I→G)→K) (i : I) (A : Finset G) (z : G) (u : S) : K :=
  if originalContextDomain S u.val i=A then g (Function.update u.val i z) else 0

/-- A single genuine sixth-Freiman law on A certifies all rows of that
type, including an unbounded number of distinct row functions. -/
theorem actual_context_type_vector_law {I G K : Type*} [DecidableEq I] [Fintype G] [DecidableEq G]
    [AddCommMonoid G] [AddCommMonoid K] {m : ℕ} (S : Finset (I→G)) (g : (I→G)→K)
    (i : I) (A : Finset G)
    (law : ∀ u∈S, IsAddFreimanHom m (originalContextDomain S u i : Set G) Set.univ
      (fun z => g (Function.update u i z))) :
    IsAddFreimanHom m (A : Set G) Set.univ (actualContextTypeVector S g i A) := by
  classical
  apply shared_domain_vector_freiman
  intro u
  by_cases found : originalContextDomain S u.val i=A
  · simpa only [actualContextTypeVector,if_pos found,found] using law u.val u.property
  · simpa only [actualContextTypeVector,if_neg found] using
      (isAddFreimanHom_const (n:=m) (A:=(A : Set G)) (Set.mem_univ (0:K)))

end E138Regularity.PhysicalProbeSampling
