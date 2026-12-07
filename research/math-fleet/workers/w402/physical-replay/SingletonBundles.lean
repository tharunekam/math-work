import NeighborBundles

namespace W402.GrowthProgram.NeighborBundles

/-- With singleton classes every ordered subset of named neighbors is covered.
No graph symmetry or exchange of marked vertices is used in this variant. -/
theorem choice_of_sublist {picked candidates : List Nat}
    (subset : picked.Sublist candidates) (fresh : Nat) :
    Choice (candidates.map (fun n => [n])) (picked.length + fresh) picked fresh := by
  induction subset with
  | slnil => simpa using Choice.finish fresh
  | @cons xs ys x previous ih =>
    simpa using Choice.add [x] 0 (Nat.zero_le _) ih
  | @cons_cons xs ys x previous ih =>
    have added := Choice.add [x] 1 (show 1 ≤ 1 from Nat.le_refl 1) ih
    simpa only [List.map_cons, List.length_cons, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, Nat.succ_add, Nat.zero_add] using added

theorem sublist_completion {picked candidates : List Nat} (subset : picked.Sublist candidates)
    {fresh capacity : Nat} (room : fresh ≤ capacity) :
    (picked, fresh) ∈ bundles (candidates.map fun n => [n]) capacity (picked.length + fresh) :=
  (choice_of_sublist subset fresh).mem room

end W402.GrowthProgram.NeighborBundles

#print axioms W402.GrowthProgram.NeighborBundles.choice_of_sublist
#print axioms W402.GrowthProgram.NeighborBundles.sublist_completion
