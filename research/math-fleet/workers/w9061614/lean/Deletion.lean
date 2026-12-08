import BoardExtension

namespace Erdos142Interval90.FortyWitnesses

private def erasePoint (s : Nat → Bool) (p i : Nat) : Bool :=
  if i = p then false else s i

private theorem count_erase (s : Nat → Bool) (p i n : Nat) (hp : s p = true) :
    count (erasePoint s p) i n + (if i ≤ p ∧ p < i + n then 1 else 0) = count s i n := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    have h := ih (i+1)
    by_cases heq : i = p
    · subst i
      simp [count, erasePoint, hp, Nat.succ_le_iff] at h ⊢
      omega
    · have iffTail : (i ≤ p ∧ p < i + (n + 1)) ↔ (i+1 ≤ p ∧ p < i+1+n) := by omega
      simp only [count, erasePoint, if_neg heq, iffTail]
      omega

theorem count_append (s : Nat → Bool) (i m n : Nat) :
    count s i (m + n) = count s i m + count s (i+m) n := by
  induction m generalizing i with
  | zero => simp [count]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [count, ih]
    have h : i + 1 + m = i + (m + 1) := by omega
    rw [h]; omega

private theorem exists_site (s : Nat → Bool) (i n : Nat) (h : 0 < count s i n) :
    ∃ p, i ≤ p ∧ p < i + n ∧ s p = true := by
  induction n generalizing i with
  | zero => simp [count] at h
  | succ n ih =>
    cases hi : s i with
    | true => exact ⟨i, by omega, by omega, hi⟩
    | false =>
      simp [count, hi] at h
      obtain ⟨p, h₁, h₂, hp⟩ := ih (i+1) h
      exact ⟨p, by omega, by omega, hp⟩

private theorem erase_free {s : Nat → Bool} {n : Nat} (h : Free s n) (p : Nat) :
    Free (erasePoint s p) n := by
  have lift (i : Nat) (hi : erasePoint s p i = true) : s i = true := by
    by_cases heq : i = p <;> simp_all [erasePoint]
  exact fun a d hd hn h₀ h₁ h₂ h₃ => h a d hd hn (lift _ h₀) (lift _ h₁) (lift _ h₂) (lift _ h₃)

private theorem restore_point (s : Nat → Bool) (p : Nat) (hp : s p = true) :
    insertPoint (erasePoint s p) p = s := by
  funext i
  by_cases heq : i = p <;> simp_all [erasePoint, insertPoint]

/-- Delete occupied sites until a free board of size 41 remains. -/
theorem exists_forty_one (s : Nat → Bool) (hs : Free s 90) (k : Nat)
    (hk : count s 0 90 = 41 + k) : ∃ t, Free t 90 ∧ count t 0 90 = 41 := by
  induction k generalizing s with
  | zero => exact ⟨s, hs, by omega⟩
  | succ k ih =>
    obtain ⟨p, _, hin, hp⟩ := exists_site s 0 90 (by omega)
    have hc := count_erase s p 0 90 hp
    simp [hin] at hc
    exact ih (erasePoint s p) (erase_free hs p) (by omega)

/-- It suffices to certify that all unbalanced free boards of size 40 are saturated.
The two half-intervals have 45 sites each. A balanced board has 20 chosen sites in each. -/
theorem upper_of_unbalanced_saturation
    (frontier : ∀ t : Nat → Bool, Free t 90 → count t 0 90 = 40 →
      count t 0 45 ≠ 20 → Saturated t 90)
    (s : Nat → Bool) (hs : Free s 90) : count s 0 90 ≤ 40 := by
  by_cases h : count s 0 90 ≤ 40
  · exact h
  exfalso
  obtain ⟨t, ht, h41⟩ := exists_forty_one s hs (count s 0 90 - 41) (by omega)
  have halves := count_append t 0 45 45
  change count t 0 90 = count t 0 45 + count t 45 45 at halves
  have pick : ∃ p, p < 90 ∧ t p = true ∧
      (count t 0 45 = 20 → p < 45) ∧ (count t 0 45 = 21 → 45 ≤ p) := by
    by_cases h20 : count t 0 45 = 20
    · obtain ⟨p, _, hp, htp⟩ := exists_site t 0 45 (by omega)
      exact ⟨p, by omega, htp, by omega, by omega⟩
    by_cases h21 : count t 0 45 = 21
    · obtain ⟨p, hlo, hhi, htp⟩ := exists_site t 45 45 (by omega)
      exact ⟨p, by omega, htp, by omega, by omega⟩
    obtain ⟨p, _, hp, htp⟩ := exists_site t 0 90 (by omega)
    exact ⟨p, by omega, htp, by omega, by omega⟩
  obtain ⟨p,hp,htp,h20,h21⟩ := pick
  have full := count_erase t p 0 90 htp
  have half := count_erase t p 0 45 htp
  simp [hp] at full
  simp only [Nat.zero_le, true_and, Nat.zero_add] at half
  have unbalanced : count (erasePoint t p) 0 45 ≠ 20 := by
    split at half <;> omega
  have sat := frontier (erasePoint t p) (erase_free ht p) (by omega) unbalanced
  have blocks := sat p hp (by simp [erasePoint])
  rw [restore_point t p htp] at blocks
  exact blocks ht

#print axioms upper_of_unbalanced_saturation

/-- A left-heavy 41-point board with at most 22 points on the left contains a
21+19 subboard. Restoring the erased site contradicts saturation. -/
theorem excludes_shallow_forty_one
    (frontier : ∀ u : Nat → Bool, Free u 90 → count u 0 45 = 21 →
      count u 45 45 = 19 → Saturated u 90)
    (t : Nat → Bool) (ht : Free t 90) (total : count t 0 90 = 41)
    (heavy : 20 < count t 0 45) (shallow : count t 0 45 ≤ 22) : False := by
  have halves : count t 0 90 = count t 0 45 + count t 45 45 := count_append t 0 45 45
  obtain ⟨p, hp, selected, side⟩ : ∃ p, p < 90 ∧ t p = true ∧
      (p < 45 ↔ count t 0 45 = 22) := by
    by_cases left : count t 0 45 = 22
    · obtain ⟨p, _, hi, on⟩ := exists_site t 0 45 (by omega)
      exact ⟨p, by omega, on, by omega⟩
    · obtain ⟨p, lo, hi, on⟩ := exists_site t 45 45 (by omega)
      exact ⟨p, by omega, on, by omega⟩
  have whole := count_erase t p 0 90 selected
  have left := count_erase t p 0 45 selected
  simp [hp] at whole
  simp only [Nat.zero_le, true_and, Nat.zero_add] at left
  have leftSize : count (erasePoint t p) 0 45 = 21 := by
    split at left <;> omega
  have halvesAfter : count (erasePoint t p) 0 90 =
      count (erasePoint t p) 0 45 + count (erasePoint t p) 45 45 :=
    count_append _ 0 45 45
  have sat := frontier _ (erase_free ht p) leftSize (by omega)
  have blocked := sat p hp (by simp [erasePoint])
  rw [restore_point t p selected] at blocked
  exact blocked ht

#print axioms excludes_shallow_forty_one

end Erdos142Interval90.FortyWitnesses
