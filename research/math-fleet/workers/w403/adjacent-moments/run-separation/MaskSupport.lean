import RunMasks

namespace AdjacentMoments.RunMasks

theorem modulus_dvd_mask (S : List Nat) (k : Nat) (h : ∀ j ∈ S, k≤j) :
    2^k ∣ mask S := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    rw [mask_cons]
    apply Nat.dvd_add
    · exact Nat.pow_dvd_pow 2 (h x (by simp))
    · exact ih (fun j hj => h j (by simp [hj]))

/-- In a strictly increasing list of exponents every summand gives precisely one set bit. -/
theorem testBit_mask_iff (S : List Nat) (hs : S.Pairwise (· < ·)) (i : Nat) :
    (mask S).testBit i = true ↔ i ∈ S := by
  induction S with
  | nil => simp
  | cons e tail ih =>
    obtain ⟨hlt,ho⟩ := List.pairwise_cons.mp hs
    obtain ⟨a,ha⟩ := modulus_dvd_mask tail (e+1) (fun j hj => hlt j hj)
    have hsmall : 2^e < 2^(e+1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos e
      omega
    have join : mask (e::tail) = mask tail ||| 2^e := by
      rw [mask_cons,ha,Nat.add_comm]
      exact Nat.two_pow_add_eq_or_of_lt hsmall a
    rw [join,Nat.testBit_or,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih ho, List.mem_cons]
    grind

theorem prefix_subset (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
    (k : Nat) (hmod : mask P % 2^k = mask S % 2^k) (hw : ∀ i ∈ P, i<k) :
    ∀ i ∈ P, i ∈ S := by
  intro i hi
  apply (testBit_mask_iff S hs i).mp
  have h := congrArg (fun n : Nat => n.testBit i) hmod
  simpa [Nat.testBit_mod_two_pow,hw i hi,(testBit_mask_iff P hp i).mpr hi] using h.symm

theorem sorted_sublist_of_subset (P S : List Nat) (hp : P.Pairwise (· < ·)) (hs : S.Pairwise (· < ·))
    (hi : ∀ i ∈ P, i ∈ S) : P.Sublist S := by
  induction S generalizing P with
  | nil =>
    cases P with
    | nil => exact .slnil
    | cons p ps => exact (by simpa using hi p (by simp) : False).elim
  | cons s ss ih =>
    obtain ⟨hs₁,hs₂⟩ := List.pairwise_cons.mp hs
    cases P with
    | nil => simp
    | cons p ps =>
      obtain ⟨hp₁,hp₂⟩ := List.pairwise_cons.mp hp
      by_cases hps : p=s
      · subst s
        apply List.Sublist.cons_cons
        apply ih ps hp₂ hs₂
        intro i him
        have h := List.mem_cons.mp (hi i (by simp [him]))
        have := hp₁ i him
        rcases h with h | h
        · omega
        · exact h
      · apply List.Sublist.cons
        apply ih (p::ps) (List.pairwise_cons.mpr ⟨hp₁,hp₂⟩) hs₂
        intro i him
        have h := List.mem_cons.mp (hi i him)
        rcases h with h | h
        · subst i
          have hh := List.mem_cons.mp (hi p (by simp))
          obtain hh | hh := hh
          · contradiction
          · have := hs₁ p hh
            rcases List.mem_cons.mp him with h | h
            · omega
            · have := hp₁ s h
              omega
        · exact h

theorem sublist_sum {P S : List Nat} (h : P.Sublist S) : P.sum≤S.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => simp only [List.sum_cons];omega
  | cons_cons x _ ih => simp only [List.sum_cons];omega

#print axioms prefix_subset
#print axioms sorted_sublist_of_subset
end AdjacentMoments.RunMasks
