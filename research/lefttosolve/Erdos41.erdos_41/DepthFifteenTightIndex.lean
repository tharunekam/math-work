module

prelude
public import Init

@[expose] public section
namespace Erdos41.DepthFifteen

private theorem residueTable : (List.range 16).all (fun i : Nat =>
    decide (i=0 ∨ i=9 ∨ (154*i^3)%243 ≠ 0)) = true := by decide

/-- Any tight coordinate at the exact depth-fifteen price must be the ninth. -/
theorem only_tight_coordinate {i x : Nat} (hi : 0 < i) (hbound : i ≤ 15)
    (heq : 243*x = 154*i^3) : i=9 ∧ x=462 := by
  have hmem : i ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hcases := of_decide_eq_true (List.all_eq_true.mp residueTable i hmem)
  have hzero : (154*i^3)%243=0 := by rw [← heq]; simp
  have index : i=9 := by
    rcases hcases with h | h | h
    · omega
    · exact h
    · exact (h hzero).elim
  subst i
  have hx : 243*x = 243*462 := heq
  exact ⟨rfl, by omega⟩

end Erdos41.DepthFifteen
#print axioms Erdos41.DepthFifteen.only_tight_coordinate
