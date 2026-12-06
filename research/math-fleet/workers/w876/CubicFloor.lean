import BlockCounting

/-!
# The cube-root lower bound between the landmarks of Sidon gluing

All counts use exclusive cutoffs. The finite-stage estimate works with
arbitrary positions of the old marks and a periodic finite template.
The last theorem passes the estimates to an infinite union.
-/

namespace SidonCounting

theorem count_union (O B : Nat → Bool) (disjoint : ∀ n, O n = true → B n = false)
    (x : Nat) :
    count (fun n => O n || B n) x = count O x + count B x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    simp only [count, ih]
    have h : (O x || B x).toNat = (O x).toNat + (B x).toNat := by
      cases ho : O x with
      | false => simp [Bool.toNat]
      | true => simp [disjoint x ho, Bool.toNat]
    omega

theorem stage_cube (O B : Nat → Bool) (disjoint : ∀ n, O n = true → B n = false)
    {p start v s K x : Nat} (positive : 0 < p) (present : p ≤ count O x)
    (mass_pos : 0 < s) (gap_bound : start ≤ K * (p * p))
    (width_bound : v ≤ s * (K * (p * p)))
    (inside : x ≤ start + v)
    (mean : ∀ k ≤ v, s * k ≤ v * count B (start + k)) :
    x ≤ K * count (fun n => O n || B n) x ^ 3 := by
  let m := count (fun n => O n || B n) x
  let r := count B x
  have hj : m = count O x + r := count_union O B disjoint x
  have hp : p ≤ m := by omega
  have hr : r + 1 ≤ m := by omega
  have hlength : x - start ≤ K * (p * p) * r := by
    by_cases hx : x ≤ start
    · have hz : x - start = 0 := by omega
      simp [hz]
    · have hk : x - start ≤ v := by omega
      have ha := mean (x - start) hk
      rw [show start + (x - start) = x by omega] at ha
      have hprod : s * (x - start) ≤ s * (K * (p * p) * r) := calc
        _ ≤ v * r := ha
        _ ≤ (s * (K * (p * p))) * r := Nat.mul_le_mul_right r width_bound
        _ = _ := Nat.mul_assoc _ _ _
      exact Nat.le_of_mul_le_mul_left hprod mass_pos
  have hsq := Nat.mul_le_mul hp hp
  change x ≤ K * m ^ 3
  calc
    x ≤ K * (p * p) + K * (p * p) * r := by omega
    _ = K * (p * p) * (r + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ (K * (m * m)) * m := Nat.mul_le_mul (Nat.mul_le_mul_left K hsq) hr
    _ = K * m ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]

/-- Old points lie below start. The same cut works at every cutoff where
at least p old marks are present, up to the new landmark. -/
theorem exists_stage_cube (O R : Nat → Bool) (start v p K : Nat)
    (old_below : ∀ n, O n = true → n < start)
    (period_pos : 0 < v) (periodic : ∀ n, R (n + v) = R n)
    (mass_pos : 0 < count R v) (positive : 0 < p)
    (gap_bound : start ≤ K * (p * p))
    (width_bound : v ≤ count R v * (K * (p * p))) :
    ∃ t < v, ∀ x ≤ start + v, p ≤ count O x →
      x ≤ K * count (fun n => O n || block R start v t n) x ^ 3 := by
  obtain ⟨t, ht, hmean⟩ := exists_block_at_mean R start v period_pos periodic
  refine ⟨t, ht, fun x hx ho => ?_⟩
  have hdis (n : Nat) (hn : O n = true) : block R start v t n = false := by
    have hb : ¬start ≤ n := by have := old_below n hn; omega
    simp [block, hb]
  exact stage_cube O (block R start v t) hdis positive ho mass_pos
    gap_bound width_bound hx hmean

/-- Cofinal landmarks allow arbitrary gaps and repeated scales. -/
theorem all_cutoffs_cube (A : Nat → Bool) (stage : Nat → Nat → Bool)
    (land : Nat → Nat) (K : Nat) (cofinal : ∀ x, ∃ n, x < land n)
    (subset : ∀ j n, stage j n = true → A n = true)
    (local_bound : ∀ j x, land j ≤ x → x < land (j + 1) → x ≤ K * count (stage j) x ^ 3) :
    ∀ x, land 0 ≤ x → x ≤ K * count A x ^ 3 := by
  intro x hx
  obtain ⟨n, hn⟩ := cofinal x
  have between : ∃ j, land j ≤ x ∧ x < land (j + 1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : x < land n
      · exact ih h
      · exact ⟨n, by omega, hn⟩
  obtain ⟨j, left, right⟩ := between
  exact Nat.le_trans (local_bound j x left right)
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (count_subset (subset j) x) 3))

end SidonCounting
