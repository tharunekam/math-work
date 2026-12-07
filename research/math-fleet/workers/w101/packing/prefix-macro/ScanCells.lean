import ScanCounts

open scoped BigOperators

namespace OblongPacking

private theorem sum_slices (K : Finset ℕ) (S : ℕ) (lo len value : ℕ → ℕ)
    (bound : ∀ k ∈ K, lo k + len k ≤ S) :
    (∑ t ∈ Finset.range S, ∑ k ∈ K.filter (fun i => lo i ≤ t ∧ t < lo i + len i), value k)
    = ∑ k ∈ K, len k * value k := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  have interval : (Finset.range S).filter (fun t => lo k ≤ t ∧ t < lo k + len k) =
      Finset.Ico (lo k) (lo k + len k) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨And.right, fun h => ⟨lt_of_lt_of_le h.2 (bound k hk),h⟩⟩
  simp [interval]

private theorem filled_line (J : Finset ℕ) (S : ℕ) (lo len : ℕ → ℕ)
    (bound : ∀ k ∈ J, lo k + len k ≤ S)
    (cover : ∀ t < S, ∃! k, k ∈ J ∧ lo k ≤ t ∧ t < lo k + len k) :
    (∑ k ∈ J, len k) = S := by
  have one (t : ℕ) (ht : t < S) :
      (J.filter (fun k => lo k ≤ t ∧ t < lo k + len k)).card = 1 := by
    obtain ⟨i,hi,unique⟩ := cover t ht
    apply Finset.card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun hj => unique j hj, fun e => e ▸ hi⟩
  have h := sum_slices J S lo len (fun _ => 1) bound
  calc
    _ = ∑ t ∈ Finset.range S, (J.filter (fun k => lo k ≤ t ∧ t < lo k + len k)).card := by
      simpa using h.symm
    _ = ∑ _t ∈ Finset.range S, (1 : ℕ) :=
      Finset.sum_congr rfl (fun t ht => one t (Finset.mem_range.mp ht))
    _ = _ := by simp

private theorem filled_slices (K : Finset ℕ) (S : ℕ) (lo aux width height : ℕ → ℕ)
    (bound : ∀ k ∈ K, lo k + width k ≤ S)
    (cover : ∀ x < S, ∀ y < S, ∃! k, k ∈ K ∧ lo k ≤ x ∧ x < lo k + width k ∧
      aux k ≤ y ∧ y < aux k + height k) (t : ℕ) (ht : t < S) :
    (∑ k ∈ K.filter (fun i => aux i ≤ t ∧ t < aux i + height i), width k) = S := by
  apply filled_line _ S lo width (fun k hk => bound k (Finset.mem_filter.mp hk).1)
  intro x hx
  obtain ⟨k,⟨hk,hx₀,hx₁,hy₀,hy₁⟩,unique⟩ := cover x hx t ht
  refine ⟨k,⟨Finset.mem_filter.mpr ⟨hk,hy₀,hy₁⟩,hx₀,hx₁⟩,?_⟩
  rintro j ⟨hj,h₀,h₁⟩
  obtain ⟨hj,a,b⟩ := Finset.mem_filter.mp hj
  exact unique j ⟨hj,h₀,h₁,a,b⟩

/-- Direct grid form of the obstruction. Every cell has a unique tile owner.
The row sums, column sums, and area identity follow from this coverage. -/
theorem alternative_scan_count_of_cells (K : Finset ℕ) (S : ℕ) (nonempty : K.Nonempty)
    (left bottom width height : ℕ → ℕ)
    (positive : ∀ k ∈ K, 0 < k)
    (sizes : ∀ k ∈ K, (width k = k ∧ height k = k+1) ∨
      (width k = k+1 ∧ height k = k))
    (bounds : ∀ k ∈ K, left k + width k ≤ S ∧ bottom k + height k ≤ S)
    (cover : ∀ x < S, ∀ y < S, ∃! k, k ∈ K ∧ left k ≤ x ∧ x < left k + width k ∧
      bottom k ≤ y ∧ y < bottom k + height k) (r : ℕ) :
    ∃ t, AttainableScanCount K S t ∧ t ≠ r := by
  have hr := filled_slices K S left bottom width height (fun k hk => (bounds k hk).1) cover
  have hc : ∀ t < S, (∑ k ∈ K.filter (fun i => left i ≤ t ∧ t < left i + width i), height k) = S := by
    apply filled_slices K S bottom left height width (fun k hk => (bounds k hk).2)
    intro y hy x hx
    obtain ⟨k,⟨hk,a,b,c,d⟩,unique⟩ := cover x hx y hy
    refine ⟨k,⟨hk,c,d,a,b⟩,?_⟩
    rintro j ⟨hj,c,d,a,b⟩
    exact unique j ⟨hj,a,b,c,d⟩
  apply alternative_scan_count K S nonempty left bottom width height positive sizes
    (fun k hk => (bounds k hk).1) (fun k hk => (bounds k hk).2) hr hc _ r
  calc
    _ = ∑ k ∈ K, height k * width k := by
      apply Finset.sum_congr rfl
      intro k hk
      rcases sizes k hk with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,Nat.mul_comm]
    _ = _ := (sum_slices K S bottom height width (fun k hk => (bounds k hk).2)).symm
    _ = ∑ _t ∈ Finset.range S, S := Finset.sum_congr rfl (fun t ht => hr t (Finset.mem_range.mp ht))
    _ = S^2 := by simp [pow_two]

end OblongPacking
