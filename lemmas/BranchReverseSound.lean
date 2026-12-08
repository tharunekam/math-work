import BranchReverseDecoder

namespace BranchReverseDecoder

/-- Every word returned by the bounded inverse has the prescribed
multiplier and deficit, and all of its edges are admissible. -/
theorem decode_sound (fuel total loss : Nat) (word : List Nat)
    (h : word ∈ decode fuel total loss) :
    word.length ≤ fuel ∧ word.prod = total ∧ defect word = loss ∧
      ∀ m ∈ word, 2 ≤ m ∧ 2 ∣ m := by
  induction fuel generalizing total loss word with
  | zero =>
    by_cases base : total = 1 ∧ loss = 0
    · rcases base with ⟨rfl, rfl⟩
      simp [decode] at h
      subst word
      simp [defect]
    · simp [decode, base] at h
  | succ fuel ih =>
    by_cases zero : loss = 0
    · subst loss
      by_cases one : total = 1
      · subst total
        simp [decode] at h
        subst word
        simp [defect]
      · simp [decode, one] at h
    by_cases one : loss = 1
    · subst loss
      by_cases good : 2 ≤ total ∧ 2 ∣ total
      · simp [decode, good] at h
        subst word
        simp [defect, good]
      · simp [decode, good] at h
    simp only [decode, if_neg zero, if_neg one, List.mem_flatMap] at h
    obtain ⟨m, hm, hmapped⟩ := h
    obtain ⟨tail, hinDecoder, hword⟩ := List.mem_map.mp hmapped
    subst word
    simp only [candidates, List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
    obtain ⟨_, hge, heven, hdiv⟩ := hm
    have mt : m ∣ total := Nat.dvd_trans hdiv (Nat.gcd_dvd_left _ _)
    have ml : m ∣ loss - 1 := Nat.dvd_trans hdiv (Nat.gcd_dvd_right _ _)
    obtain ⟨hlen, hprod, hdef, hall⟩ := ih _ _ _ hinDecoder
    refine ⟨by simpa using Nat.succ_le_succ hlen, ?_, ?_, ?_⟩
    · simpa [hprod] using Nat.mul_div_cancel' mt
    · change m * defect tail + 1 = loss
      rw [hdef, Nat.mul_div_cancel' ml]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact ⟨hge, heven⟩
      · exact hall x ht

theorem mem_decode_iff (word : List Nat) (fuel total loss : Nat) :
    word ∈ decode fuel total loss ↔
    word.length ≤ fuel ∧ word.prod = total ∧ defect word = loss ∧
      ∀ m ∈ word, 2 ≤ m ∧ 2 ∣ m := by
  refine ⟨decode_sound fuel total loss word, ?_⟩
  rintro ⟨hlen, rfl, rfl, hgood⟩
  exact decode_complete word fuel hlen hgood

end BranchReverseDecoder
