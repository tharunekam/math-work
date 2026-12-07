import Std

namespace FourTermInterval

/-- No nonconstant four-term progression of chosen indices in the half-open interval. -/
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

/-- Reject an insertion precisely when it completes a progression with earlier choices. -/
def allowed (prior : List Nat) (i : Nat) : Bool :=
  (List.range (i / 3 + 1)).all fun d =>
    d == 0 || !(prior.contains (i-d) && prior.contains (i-2*d) && prior.contains (i-3*d))

theorem allowed_of_free {chosen : Nat → Bool} {n i : Nat} {prior : List Nat}
    (h : Free chosen n) (hi : i < n) (hchoose : chosen i = true)
    (hp : ∀ y ∈ prior, chosen y = true) : allowed prior i = true := by
  unfold allowed
  apply List.all_eq_true.mpr
  intro d hd
  have hbound := List.mem_range.mp hd
  by_cases zero : d = 0
  · simp [zero]
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_imp]
    right
    intro hpair
    have pair : i-d ∈ prior ∧ i-2*d ∈ prior := by
      simpa only [Bool.and_eq_true, List.contains_iff_mem] using hpair
    apply Bool.eq_false_iff.mpr
    intro hd3
    have dp : 0 < d := by omega
    have endp : i-3*d+3*d = i := by omega
    have mid1 : i-3*d+d = i-2*d := by omega
    have mid2 : i-3*d+2*d = i-d := by omega
    apply h (i-3*d) d dp (by omega) (hp _ (List.contains_iff_mem.mp hd3))
    · rw [mid1]; exact hp _ pair.2
    · rw [mid2]; exact hp _ pair.1
    · rw [endp]; exact hchoose

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

theorem count_le (chosen : Nat → Bool) (i left : Nat) : count chosen i left ≤ left := by
  induction left generalizing i with
  | zero => simp [count]
  | succ left ih =>
    have h := ih (i+1)
    simp only [count]
    split <;> omega

/-- Search every subset which could still reach the requested size. -/
def search : Nat → Nat → List Nat → Nat → Bool
  | _, _, _, 0 => true
  | 0, _, _, _+1 => false
  | left+1, i, prior, need+1 =>
    decide (need ≤ left) &&
      ((allowed prior i && search left (i+1) (i::prior) need) ||
       search left (i+1) prior (need+1))

theorem search_complete {chosen : Nat → Bool} {n : Nat} (free : Free chosen n)
    (left i : Nat) (prior : List Nat) (need : Nat) (hi : i+left ≤ n)
    (hp : ∀ y ∈ prior, chosen y = true) (hn : need ≤ count chosen i left) :
    search left i prior need = true := by
  induction left generalizing i prior need with
  | zero =>
    have h : need = 0 := by simpa [count] using hn
    simp [h, search]
  | succ left ih =>
    cases need with
    | zero => simp [search]
    | succ k =>
      have bound := count_le chosen i (left+1)
      have enough : k ≤ left := by omega
      simp only [search, enough, decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
      cases hc : chosen i with
      | false =>
        right
        apply ih (i+1) prior (k+1) (by omega) hp
        simpa [count, hc] using hn
      | true =>
        left
        refine ⟨allowed_of_free free (by omega) hc hp, ?_⟩
        apply ih (i+1) (i::prior) k (by omega)
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hc
          · exact hp y hmem
        · simp only [count, hc, if_true] at hn
          omega

theorem upper_of_search {n k : Nat} (checked : search n 0 [] (k+1) = false)
    {chosen : Nat → Bool} (free : Free chosen n) : count chosen 0 n ≤ k := by
  by_cases h : count chosen 0 n ≤ k
  · exact h
  exfalso
  have impossible := search_complete free n 0 [] (k+1) (by omega) (by simp) (by omega)
  simp [checked] at impossible

theorem upper12 {chosen : Nat → Bool} (h : Free chosen 12) : count chosen 0 12 ≤ 8 :=
  upper_of_search (by decide +kernel) h

#print axioms upper12

end FourTermInterval
