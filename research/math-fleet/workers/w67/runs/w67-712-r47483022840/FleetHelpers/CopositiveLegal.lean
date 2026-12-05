import FleetHelpers.CopositiveCoverage

noncomputable section
namespace FleetHelpers.CopositiveLegal
open Finset CopositiveFaces CopositiveSupport
variable {I : Type*} [Fintype I] [DecidableEq I]

def compatiblePair (M : Matrix I) (i j : I) :=
  i=j ∨ M i j≤0 ∨ (M i j)^2<M i i*M j j

def legal (M : Matrix I) (x : I→ℝ) :=
  ∀ i j,0<x i→0<x j→compatiblePair M i j

def correct (M : Matrix I) (S : Finset I) :=
  ∀ x : I→ℝ,(∀ i,0≤x i)→supported S x→legal M x→0≤pair M x x

theorem of_nonnegative {M : Matrix I} {S : Finset I} (h : nonnegative M S) : correct M S :=
  fun x xn xs _=>h x xn xs

theorem smaller {M : Matrix I} {S T : Finset I} (st : S⊆T) (ht : correct M T) :
    correct M S := fun x hn hs hl=>ht x hn (fun i hi=>hs i (fun j=>hi (st j))) hl

theorem branch (M : Matrix I) (S T : Finset I) (i : I)
    (keep : ∀ j∈S,compatiblePair M i j→j∈T)
    (absent : correct M (S.erase i)) (present : correct M T) : correct M S := by
  intro x xn xs hl
  by_cases eq : x i=0
  · apply absent x xn _ hl
    intro j hj
    by_cases ji : j=i
    · simpa only [ji] using eq
    · exact xs j (fun mem=>hj (mem_erase.mpr ⟨ji,mem⟩))
  · have ip : 0<x i := lt_of_le_of_ne (xn i) (Ne.symm eq)
    apply present x xn _ hl
    intro j hj
    by_contra nz
    have jp : 0<x j := lt_of_le_of_ne (xn j) (Ne.symm nz)
    have mem : j∈S := by by_contra h; exact nz (xs j h)
    exact hj (keep j mem (hl i j ip jp))

theorem transport (M : Matrix I) (p : Equiv.Perm I) (invariant : ∀ i j,M (p i) (p j)=M i j)
    (S T : Finset I) (image : ∀ i,p i∈S→i∈T) (done : correct M T) :
    correct M S := by
  intro x xn xs hl
  have sup : supported T (fun i=>x (p i)) :=
    fun i hi=>xs (p i) (fun mem=>hi (image i mem))
  have reg : legal M (fun i=>x (p i)) := by
    intro i j hi hj
    have hh := hl (p i) (p j) hi hj
    simpa only [compatiblePair,p.injective.eq_iff,invariant] using hh
  have h := done _ (fun i=>xn _) sup reg
  rwa [CopositiveCoverage.renamed_value M p invariant] at h

theorem complete (M : Matrix I) (sym : ∀ i j,M i j=M j i) (diagonal : ∀ i,0<M i i)
    (all : correct M univ) : nonnegative M univ := by
  intro x xn _
  by_contra! badx
  obtain ⟨z,hz⟩ := obtain_minimal M ⟨x,xn,badx⟩
  have good : legal M z := by
    intro i j hi hj
    by_cases eq : i=j
    · exact Or.inl eq
    by_cases ne : M i j≤0
    · exact Or.inr (Or.inl ne)
    exact Or.inr (Or.inr (compatible M sym diagonal hz eq hi hj (lt_of_not_ge ne)))
  have some := all z hz.1.1 (fun j hj=>(hj (mem_univ _)).elim) good
  exact (not_lt_of_ge some) hz.1.2

end FleetHelpers.CopositiveLegal
