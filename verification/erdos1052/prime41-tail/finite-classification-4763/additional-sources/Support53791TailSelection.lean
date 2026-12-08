import Support53791TailForest

/-! Construct the selected edge directly from the finite physical tail,
choosing the first smaller ordinary divisor of a successor when one exists. -/
namespace Erdos1052.Support53791.Tail.Forest

def firstSupplier (vertices : List Nat) (p : Nat) : Option Nat :=
  vertices.find? (fun q => decide (q<p ∧ q ∣ p+1))

theorem chosen_supplier {vertices p q} (e : firstSupplier vertices p = some q) :
    q ∈ vertices ∧ q < p ∧ q ∣ p+1 :=
  ⟨List.mem_of_find?_eq_some e,of_decide_eq_true (List.find?_some e)⟩

theorem no_supplier {vertices p} : firstSupplier vertices p = none ↔
    ∀ q ∈ vertices, q < p → ¬ q ∣ p+1 := by
  unfold firstSupplier
  rw [List.find?_eq_none]
  constructor
  · intro h q mem lt dvd
    exact h q mem (decide_eq_true ⟨lt,dvd⟩)
  · intro h q mem facts
    have f : q<p ∧ q ∣ p+1 := of_decide_eq_true facts
    exact h q mem f.1 f.2

/-- The only graph premise is that two distinct ordinary successors cannot
consume the same smaller ordinary prime. The function that chooses one child
per nonboundary vertex is constructed from the finite list. -/
theorem choose_suppliers (vertices : List Nat) (distinct : vertices.Nodup)
    (unique : ∀ p ∈ vertices, ∀ r ∈ vertices, ∀ q ∈ vertices,
      q<p → q<r → q ∣ p+1 → q ∣ r+1 → p=r)
    (Q : Nat) (charge : Nat → Nat) (range : ∀ p ∈ vertices, C < p)
    (exactCost : ∀ p ∈ vertices, (p-1)*charge p = Q) :
    ∃ cs : List Chain, vertices.Perm (cs.flatMap Chain.vertices) ∧
      (∀ c ∈ cs, Legal Q charge c) ∧
      ∀ q, (q ∈ vertices ∧ ∀ r ∈ vertices, r<q → ¬ r ∣ q+1) ↔ q ∈ cs.map Chain.leaf := by
  let edge := firstSupplier vertices
  have closed : Closed vertices edge := fun _ _ _ e =>
    ⟨(chosen_supplier e).1,(chosen_supplier e).2.1⟩
  have inj : UniqueParent vertices edge := fun p hp r hr q ep er =>
    unique p hp r hr q (chosen_supplier ep).1 (chosen_supplier ep).2.1 (chosen_supplier er).2.1
      (chosen_supplier ep).2.2 (chosen_supplier er).2.2
  obtain ⟨cs,perm,legal,boundaries⟩ := decompose_suppliers vertices edge distinct closed inj
    (fun _ _ _ e => (chosen_supplier e).2.2) Q charge range exactCost
  refine ⟨cs,perm,fun c hc => (legal c hc).2,?_⟩
  intro q
  simpa only [edge,no_supplier] using boundaries q

end Erdos1052.Support53791.Tail.Forest
