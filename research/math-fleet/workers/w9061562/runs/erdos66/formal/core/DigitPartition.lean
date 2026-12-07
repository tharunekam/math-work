import MixedShiftBijection

namespace Erdos66Digital

/-- Every nonzero binary place belongs to the given set of positions. -/
def Supported (places : Nat → Bool) (x : Nat) : Prop :=
  ∀ i, x.testBit i = true → places i = true

def selectDigits (places : Nat → Bool) (n : Nat) : Nat :=
  if h : n = 0 then 0 else
    2 * selectDigits (fun i => places (i+1)) (n/2) + (if places 0 then n%2 else 0)
termination_by n
decreasing_by omega

private theorem select_step (s : Nat → Bool) (n : Nat) :
    selectDigits s n = 2 * selectDigits (fun i => s (i+1)) (n/2) + (if s 0 then n%2 else 0) := by
  by_cases hn : n = 0
  · subst n
    simp [selectDigits]
  · rw [selectDigits]
    simp [hn]

private theorem select_bit (s : Nat → Bool) (n i : Nat) :
    (selectDigits s n).testBit i = (n.testBit i && s i) := by
  induction i generalizing s n with
  | zero =>
    rw [select_step, Nat.testBit_zero, Nat.testBit_zero]
    cases s 0 <;> simp <;> omega
  | succ i ih =>
    rw [Nat.testBit_add_one, Nat.testBit_add_one, select_step]
    have hhalf : (2 * selectDigits (fun j => s (j+1)) (n/2) +
        (if s 0 then n%2 else 0)) / 2 = selectDigits (fun j => s (j+1)) (n/2) := by
      cases s 0 <;> simp <;> omega
    rw [hhalf, ih]

private theorem select_supported (s : Nat → Bool) (n : Nat) : Supported s (selectDigits s n) := by
  intro i hi
  rw [select_bit] at hi
  exact (Bool.and_eq_true_iff.mp hi).2

private theorem select_complement_sum (s : Nat → Bool) (n : Nat) :
    selectDigits s n + selectDigits (fun i => !s i) n = n := by
  by_cases hn : n = 0
  · subst n; simp [selectDigits]
  · have h := select_complement_sum (fun i => s (i+1)) (n/2)
    rw [select_step s n, select_step (fun i => !s i) n]
    change selectDigits (fun i => s (i+1)) (n/2) +
      selectDigits (fun i => !s (i+1)) (n/2) = n / 2 at h
    cases s 0 <;> simp <;> omega
termination_by n
decreasing_by omega

private theorem supported_half {s : Nat → Bool} {n : Nat} (h : Supported s n) :
    Supported (fun i => s (i+1)) (n/2) := by
  intro i hi
  apply h (i+1)
  rwa [Nat.testBit_add_one]

private theorem select_unique (s : Nat → Bool) (x y : Nat)
    (hx : Supported s x) (hy : Supported (fun i => !s i) y) : selectDigits s (x+y) = x := by
  by_cases hz : x + y = 0
  · have : x=0 := by omega
    rw [hz, this]; simp [selectDigits]
  · have h := select_unique (fun i => s (i+1)) (x/2) (y/2) (supported_half hx) (supported_half hy)
    have hbit : (if s 0 then (x+y)%2 else 0) = x%2 ∧ (x+y)/2 = x/2 + y/2 := by
      cases hs : s 0 with
      | false =>
        have he : x%2 = 0 := by
          by_cases he : x%2 = 0
          · exact he
          · have ho : x%2 = 1 := by omega
            have bad := hx 0 (Nat.mod_two_eq_one_iff_testBit_zero.mp ho)
            simp [hs] at bad
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      | true =>
        have he : y%2 = 0 := by
          by_cases he : y%2 = 0
          · exact he
          · have ho : y%2 = 1 := by omega
            have bad := hy 0 (Nat.mod_two_eq_one_iff_testBit_zero.mp ho)
            simp [hs] at bad
        simp only [↓reduceIte]
        omega
    rw [select_step, hbit.1, hbit.2, h]
    omega
termination_by x+y
decreasing_by omega

/-- The binary positions can be divided in any way, including the variable-length blocks. -/
def binaryDecomposition (s : Nat → Bool) : Decomposition (Supported s) (Supported (fun i => !s i)) where
  low := selectDigits s
  high := selectDigits (fun i => !s i)
  low_mem := select_supported s
  high_mem := select_supported _
  add_parts := select_complement_sum s
  unique_parts := by
    intro x y hx hy
    refine ⟨select_unique s x y hx hy, ?_⟩
    rw [Nat.add_comm]
    apply select_unique _ y x hy
    simpa [Supported] using hx

end Erdos66Digital

#print axioms Erdos66Digital.binaryDecomposition
