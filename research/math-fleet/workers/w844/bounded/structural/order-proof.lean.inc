open H2Enum H2Primes H2TargetOrd

/-- The lower half of a bit index tree precedes every index in its upper half. -/
private theorem enum_order : ∀ (d m off : ℕ) (acc : List ℕ),
    acc.Pairwise (· < ·) → (∀ x ∈ acc, off + 2^d ≤ x) →
    (enumAcc d m off acc).Pairwise (· < ·) ∧
    ∀ x ∈ enumAcc d m off acc, off ≤ x := by
  intro d
  induction d with
  | zero =>
    intro m off acc order lower
    rw [enumAcc_zero]
    split_ifs
    · exact ⟨order, fun x hx => le_trans (Nat.le_add_right _ _) (lower x hx)⟩
    · refine ⟨List.pairwise_cons.mpr ⟨?_, order⟩, ?_⟩
      · intro x hx
        have h := lower x hx
        simpa using h
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact le_trans (Nat.le_add_right _ _) (lower x hx)
  | succ d ih =>
    intro m off acc order lower
    rw [enumAcc_succ]
    split_ifs
    · exact ⟨order, fun x hx => le_trans (Nat.le_add_right _ _) (lower x hx)⟩
    · have width : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
      obtain ⟨upperOrder, upperLower⟩ := ih (m >>> 2^d) (off + 2^d) acc order
        (fun x hx => by have h := lower x hx; rw [width] at h; omega)
      exact ih (m % 2^(2^d)) off _ upperOrder upperLower

private theorem primesE_order (S k a b d : ℕ) :
    (primesE S k a b d).Pairwise (· < ·) := by
  unfold primesE
  rw [lmapN_eq, List.pairwise_map]
  apply List.Pairwise.imp (l := enumAcc d _ 0 []) (R := (· < ·))
  · intro i j hij
    omega
  · exact (enum_order _ _ _ [] (by simp) (by simp)).1

/-- The canonical ordered prime list obtains its order from the enumeration,
independently of the numerical prime mask or the requested cutoff. -/
theorem primes_order {y : ℕ} (low : 177 ≤ y+1) (high : y ≤ 31110) :
    (primes y).Pairwise (· < ·) := by
  have small_bounds : ∀ p ∈ ([2,3,5,7,11,13] : List ℕ), p < 14 := by decide
  have first := @primesE_spec 128 14 14 177 7 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have second := @primesE_spec 16384 177 177 (y+1) 14 (by decide) (by decide)
    (by norm_num; omega) (by omega) (by norm_num; omega)
  change (([2,3,5,7,11,13] ++ primesE 128 14 14 177 7) ++
    primesE 16384 177 177 (y+1) 14).Pairwise (· < ·)
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨by decide, primesE_order _ _ _ _ _, ?_⟩,
    primesE_order _ _ _ _ _, ?_⟩
  · intro p hp q hq
    exact (small_bounds p hp).trans_le (((first.2 q).mp hq).2.1)
  · intro p hp q hq
    have lo := ((second.2 q).mp hq).2.1
    rcases List.mem_append.mp hp with hp | hp
    · have h := small_bounds p hp
      omega
    · exact (((first.2 p).mp hp).2.2).trans_le lo
