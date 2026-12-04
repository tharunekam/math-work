import W19BoundedPivot

/-! Exact interpretation of the finite nested pivot statistic. -/

namespace W19BoundedPivot

theorem outerCutSpec (blocks : List (List ℕ))
    (hne : ∀ ds ∈ blocks, ds ≠ []) (k : ℕ)
    (hk : k < (blocks.map mass).sum) :
    ∃ pre ds tail, blocks = pre ++ ds :: tail ∧
      cutPivot k (outerCounts blocks) = (pre.length, (pre.map mass).sum) ∧
      (pre.map mass).sum ≤ k ∧ k < (pre.map mass).sum + mass ds := by
  have hk' : k < mass (outerCounts blocks) := by
    rw [outer_mass blocks hne]
    exact hk
  obtain ⟨preN, d, tailN, he, hp, hlo, hhi⟩ := cutPivotSpec _ k hk'
  change blocks.map (fun bs => mass bs - 1) = preN ++ d :: tailN at he
  obtain ⟨pre, rest, hblocks, hpre, hrest⟩ := List.map_eq_append_iff.mp he
  obtain ⟨ds, tail, rfl, hds, _⟩ := List.map_eq_cons_iff.mp hrest
  have hnpre : ∀ bs ∈ pre, bs ≠ [] := by
    intro bs hb
    apply hne bs
    rw [hblocks]
    exact List.mem_append_left _ hb
  have hpds : 0 < mass ds := by
    apply mass_pos
    apply hne ds
    rw [hblocks]
    simp
  have hlen : preN.length = pre.length := by rw [← hpre, List.length_map]
  have hmass : mass preN = (pre.map mass).sum := by
    rw [← hpre]
    exact outer_mass pre hnpre
  have hd : d + 1 = mass ds := by omega
  refine ⟨pre, ds, tail, hblocks, ?_, ?_, ?_⟩
  · simpa only [hlen, hmass] using hp
  · simpa only [hmass] using hlo
  · simpa only [hmass, hd] using hhi

/-- The four finite coordinates identify the actual outer block and inner
block containing cut k. All future suffix lengths remain unrestricted. -/
theorem nestedPivotSpec (blocks : List (List ℕ))
    (hne : ∀ ds ∈ blocks, ds ≠ []) (k : ℕ)
    (hk : k < (blocks.map mass).sum) :
    ∃ pre ds tail left d right,
      blocks = pre ++ ds :: tail ∧ ds = left ++ d :: right ∧
      (nestedPivot k blocks).1.1.val = pre.length ∧
      (nestedPivot k blocks).1.2.val = (pre.map mass).sum ∧
      (nestedPivot k blocks).2.1.val = left.length ∧
      (nestedPivot k blocks).2.2.val = (pre.map mass).sum + mass left ∧
      (pre.map mass).sum + mass left ≤ k ∧
      k < (pre.map mass).sum + mass left + (d + 1) := by
  obtain ⟨pre, ds, tail, hblocks, hp, hlo, hhi⟩ := outerCutSpec blocks hne k hk
  have hlocal : k - (pre.map mass).sum < mass ds := by omega
  obtain ⟨left, d, right, hds, hip, hllo, hlhi⟩ := cutPivotSpec ds _ hlocal
  have hget : (blocks[pre.length]?).getD [] = ds := by
    rw [hblocks, List.getElem?_append_right (Nat.le_refl _)]
    simp
  refine ⟨pre, ds, tail, left, d, right, hblocks, hds, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nestedPivot, boundedPivot, hp]
  · simp [nestedPivot, boundedPivot, hp]
  · simp [nestedPivot, boundedPivot, hp, hget, hip]
  · simp [nestedPivot, boundedPivot, hp, hget, hip]
  · omega
  · omega

end W19BoundedPivot
