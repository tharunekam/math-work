import W868Draft.FiveWordCayleyRamsey
import W868Draft.OddSupportCover

/-!
# FiveWordCayleyGraph

The five-word Cayley graph has odd support on each edge, a countable triangle-free cover, and monochromatic triangles in every finite edge colouring.
-/

namespace W868.FiveWordRamsey

/-- Undirected Cayley adjacency for the two signed orientations of (++−++). -/
def graph : SimpleGraph Vertex where
  Adj x y := PositiveVector x y ∨ PositiveVector y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => h.elim (positiveVector_irrefl x) (positiveVector_irrefl x)⟩

private theorem difference_count (n : ℕ) (x y : Fin n → Fin 3) :
    (differences (List.ofFn x) (List.ofFn y)).length =
      ∑ i : Fin n, if x i ≠ y i then 1 else 0 := by
  induction n with
  | zero => simp [differences]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
    by_cases eq : x 0 = y 0 <;> simp [differences,eq,ih,Nat.add_comm]

theorem positive_support_card {x y : Vertex} (h : PositiveVector x y) :
    (x-y).support.card = 5 := by
  classical
  obtain ⟨n,beyond,word⟩ := h
  have support : (x-y).support = (Finset.range n).filter (fun i => x i ≠ y i) := by
    ext i
    by_cases lt : i < n
    · simp [Finsupp.mem_support_iff,Finsupp.sub_apply,lt,sub_eq_zero]
    · simp [Finsupp.mem_support_iff,Finsupp.sub_apply,lt,beyond i (Nat.le_of_not_gt lt)]
  have count := difference_count n (fun i => x i) (fun i => y i)
  change (differences (initial n x) (initial n y)).length = _ at count
  rw [word] at count
  rw [support,Finset.card_filter,← Fin.sum_univ_eq_sum_range]
  exact count.symm

theorem graph_countably_coverable : Erdos595.IsCountableUnionOfTriangleFree graph := by
  apply W868.OddSupport.cover_of_odd_difference graph id
  intro x y xy
  change Odd (x-y).support.card
  rcases xy with h | h
  · rw [positive_support_card h]
    decide
  · have same : (x-y).support = (y-x).support := by
      ext i
      simp [Finsupp.mem_support_iff,Finsupp.sub_apply,sub_eq_zero,ne_comm]
    rw [same,positive_support_card h]
    decide

/-- The edge-colouring theorem for the very same undirected graph. -/
theorem graph_finite_ramsey {K : Type} [Finite K] (paint : Sym2 Vertex → K) :
    ∃ x y z, graph.Adj x y ∧ graph.Adj y z ∧ graph.Adj x z ∧
      paint s(x,y) = paint s(y,z) ∧ paint s(y,z) = paint s(x,z) := by
  obtain ⟨x,y,z,_,_,_,xy,yz,xz,h,k⟩ := finite_cayley_ramsey (fun u v => paint s(u,v))
  exact ⟨x,y,z,Or.inl xy,Or.inl yz,Or.inl xz,h,k⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.positive_support_card
#print axioms W868.FiveWordRamsey.graph_countably_coverable
#print axioms W868.FiveWordRamsey.graph_finite_ramsey
