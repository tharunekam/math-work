module

public import ExteriorCoreNorm
public import FiniteMatrixProduct

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- The actual exterior incidence Gram on the core vertices. -/
def coreGram (F : Family p s q) : NatMatrix (4*p) (4*p) :=
  product (crossAdj F) (transposed (crossAdj F))

/-- Distinct core vertices with no common neighbor in the entire graph. -/
def coreLeave (F : Family p s q) : NatMatrix (4*p) (4*p) := fun i j =>
  if i≠j ∧ walks F (.inl i) (.inl j)=0 then 1 else 0

private theorem zero_walks (F : Family p s q) {a b : Vertex p s}
    (h : ¬∃ z, F.adjacent a z=true ∧ F.adjacent b z=true) : walks F a b=0 := by
  have term (z : Vertex p s) : (F.adjacent a z).toNat*(F.adjacent z b).toNat=0 := by
    by_cases hz : F.adjacent a z=true
    · have second : F.adjacent z b=false :=
        Bool.eq_false_iff.mpr (fun e => h ⟨z,hz,(F.symmetric b z).trans e⟩)
      simp [second]
    · simp [Bool.eq_false_iff.mpr hz]
  unfold walks
  rw [sum_congr (fun z => term (.inl z)),sum_congr (fun z => term (.inr z)),sum_const,sum_const]
  omega

theorem coreLeave_iff (F : Family p s q) (i j : Fin (4*p)) :
    coreLeave F i j=1 ↔ i≠j ∧
      ¬∃ z, F.adjacent (.inl i) z=true ∧ F.adjacent (.inl j) z=true := by
  unfold coreLeave
  constructor
  · intro e
    split at e
    · rename_i accepted
      refine ⟨accepted.1,?_⟩
      intro z
      have w := unique_walk_count F (fun eq => accepted.1 (Sum.inl.inj eq)) z
      omega
    · contradiction
  · rintro ⟨neq,absent⟩
    simp [neq,zero_walks F absent]

private theorem walks_self (F : Family p s q) (i : Fin (4*p)) :
    walks F (.inl i) (.inl i)=q+3 := by
  have edge (v : Vertex p s) : (F.adjacent (.inl i) v).toNat*(F.adjacent v (.inl i)).toNat =
      (F.adjacent (.inl i) v).toNat := by
    rw [F.symmetric v (.inl i)]
    cases F.adjacent (.inl i) v <;> decide
  unfold walks
  rw [sum_congr (fun k => edge (.inl k)),sum_congr (fun k => edge (.inr k))]
  exact F.degree i

theorem core_product_walks (F : Family p s q) (i j : Fin (4*p)) :
    product (coreAdj F) (coreAdj F) i j+coreGram F i j=walks F (.inl i) (.inl j) := by
  unfold product coreGram walks
  congr 1
  apply sum_congr
  intro z
  change crossAdj F i z*(F.adjacent (.inl j) (.inr z)).toNat=
    crossAdj F i z*(F.adjacent (.inr z) (.inl j)).toNat
  rw [F.symmetric (.inl j) (.inr z)]

/-- The full core block of the host-square identity, in subtraction-free form:
C² + BBᵀ + L = J + (q+2)I. -/
theorem core_gram_identity (F : Family p s q) :
    plus (plus (product (coreAdj F) (coreAdj F)) (coreGram F)) (coreLeave F) =
      plus allOnes (diagonal (q+2)) := by
  funext i j
  change product (coreAdj F) (coreAdj F) i j+coreGram F i j+coreLeave F i j =
    1+(if i=j then q+2 else 0)
  rw [core_product_walks]
  by_cases e : i=j
  · subst j
    simp [coreLeave,walks_self]
    omega
  · by_cases common : ∃ z, F.adjacent (.inl i) z=true ∧ F.adjacent (.inl j) z=true
    · have w := unique_walk_count F (fun eq => e (Sum.inl.inj eq)) common
      simp [coreLeave,w,e]
    · simp [coreLeave,zero_walks F common,e]

private theorem core_symm (F : Family p s q) : transposed (coreAdj F)=coreAdj F := by
  funext i j
  exact congrArg Bool.toNat (F.symmetric (.inl j) (.inl i))

private theorem exterior_symm (F : Family p s q) : transposed (exteriorAdj F)=exteriorAdj F := by
  funext i j
  exact congrArg Bool.toNat (F.symmetric (.inr j) (.inr i))

/-- Because each core row of B has two ones, J Bᵀ and B J are identical. -/
private theorem cross_ones (F : Family p s q) :
    product allOnes (transposed (crossAdj F)) = product (crossAdj F) allOnes := by
  funext i j
  change finiteSum (fun k => 1*crossAdj F j k)=finiteSum (fun k => crossAdj F i k*1)
  simp only [Nat.one_mul,Nat.mul_one]
  exact (F.exteriorDegree j).trans (F.exteriorDegree i).symm

theorem core_commutes_gram (F : Family p s q) : Commutes (coreAdj F) (coreGram F) := by
  let C := coreAdj F
  let B := crossAdj F
  let E := exteriorAdj F
  let T := transposed B
  have cross : plus (product C B) (product B E)=allOnes := by
    funext i j
    exact cross_block_identity F i j
  have recross : plus (product T C) (product E T)=allOnes := by
    have back := congrArg transposed cross
    change plus (transposed (product C B)) (transposed (product B E))=allOnes at back
    rw [transpose_product,transpose_product] at back
    change plus (product T (transposed (coreAdj F))) (product (transposed (exteriorAdj F)) T)=allOnes at back
    rwa [core_symm,exterior_symm] at back
  have left := congrArg (fun X => product X T) cross
  have right := congrArg (product B) recross
  change product (plus (product C B) (product B E)) T=product allOnes T at left
  change product B (plus (product T C) (product E T))=product B allOnes at right
  rw [plus_product,product_assoc,product_assoc] at left
  rw [product_plus,←product_assoc B T C] at right
  have same : product allOnes T=product B allOnes := cross_ones F
  have two := left.trans (same.trans right.symm)
  funext i j
  have e := congrFun (congrFun two i) j
  change product C (product B T) i j + product B (product E T) i j =
    product (product B T) C i j+product B (product E T) i j at e
  exact Nat.add_right_cancel e

theorem gram_row (F : Family p s q) (i : Fin (4*p)) :
    finiteSum (coreGram F i)=4*p-(q*q+q+1) := by
  change finiteSum (fun j => finiteSum (fun z => crossAdj F i z*crossAdj F j z))=_
  rw [sum_swap]
  calc _ = finiteSum (fun z => crossAdj F i z*coreNeighbors F z) := by
             apply sum_congr
             intro z
             exact sum_scale _ _
       _ = _ := incidence_times_degree F i

/-- The induced core adjacency commutes with the actual core leave. -/
theorem core_commutes_leave (F : Family p s q) : Commutes (coreAdj F) (coreLeave F) := by
  apply commute_last _ _ _ _ _ _ (core_gram_identity F)
  · exact commute_square _ _ rfl
  · exact core_commutes_gram F
  · exact commute_ones _ (fun i j => congrArg Bool.toNat (F.symmetric (.inl i) (.inl j))) (core_degree F)
  · exact commute_diagonal _ _

/-- The exterior-incidence Gram preserves every eigenspace of the core leave
after extending these commuting integral matrices to a field. -/
theorem gram_commutes_leave (F : Family p s q) : Commutes (coreGram F) (coreLeave F) := by
  apply commute_last _ _ _ _ _ _ (core_gram_identity F)
  · exact commute_square _ _ (core_commutes_gram F).symm
  · rfl
  · apply commute_ones _ _ (gram_row F)
    intro i j
    exact sum_congr (fun z => Nat.mul_comm _ _)
  · exact commute_diagonal _ _

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.core_gram_identity
#print axioms Erdos552.ExteriorGraph.core_commutes_leave
#print axioms Erdos552.ExteriorGraph.gram_commutes_leave
