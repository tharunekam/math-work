private theorem product_factors (xs : List ℕ) (unique : xs.Nodup) :
    (∏ f ∈ xs.toFinset, f) = SubsetCore.product xs := by
  induction xs with
  | nil => simp [SubsetCore.product]
  | cons f fs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have notMem : f ∉ fs.toFinset := fun member => fresh (List.mem_toFinset.mp member)
    rw [List.toFinset_cons,Finset.prod_insert notMem,SubsetCore.product,ih rest]

private theorem covered_scan (upper : ℕ) (test : ℕ → Finset ℕ → Bool) (xs : List ℕ)
    (unique : xs.Nodup) (seed : ℕ) (U : Finset ℕ) (covered : U ⊆ xs.toFinset)
    (positive : 0 < ∏ f∈U,f) (bounded : seed*(∏ f∈U,f) ≤ upper)
    (passed : SubsetCore.scan upper (fun n ys => test n ys.toFinset) xs seed [] = true) :
    test (seed*(∏ f∈U,f)) U = true := by
  let ys := xs.filter (fun f => decide (f ∈ U))
  have eqSet : ys.toFinset = U := by
    ext a
    constructor
    · intro member
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp member)).2
    · intro member
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (covered member),decide_eq_true member⟩)
  have sub : ys.Sublist xs := List.filter_sublist
  have same : SubsetCore.product ys = ∏ f∈U,f := by
    rw [← product_factors ys (sub.nodup unique),eqSet]
  have reached := SubsetCore.sound upper (fun n zs => test n zs.toFinset) sub seed []
    (same.symm ▸ positive) (same.symm ▸ bounded) passed
  simpa only [same,List.append_nil,List.toFinset_reverse,eqSet] using reached
