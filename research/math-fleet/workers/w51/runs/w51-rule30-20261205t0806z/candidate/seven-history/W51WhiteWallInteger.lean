import W51IsolatedDriver
import W51ForcedPacked

/-! Arithmetic form of Hee-San's isolated-driver hypothesis R2.H2.
The finite western row is the binary expansion of n, least significant
bit at the wall. At a white wall the entire next row is a single
integer formed with shifts, bitwise OR, and XOR. -/
namespace W51.WhiteWallInteger
open W51.ForcedHalf W51.IsolatedDriver

def step (n : Nat) : Nat := (n >>> 1) ^^^ (n ||| (2*n))

def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => step (orbit n t)

private theorem packed (n t : Nat) : W51.ForcedPacked.rows (fun _ => false) n t=orbit n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (W51.ForcedPacked.rows (fun _ => false) n t)=step (orbit n t)
    rw [ih]

def western (n t j : Nat) := (orbit n t).testBit j

theorem integer_half (n : Nat) : Evolves (fun _ => false) (western n) ∧ FiniteRow (western n) := by
  have paths := W51.ForcedPacked.physical (fun _ => false) n
  have eq : W51.ForcedPacked.cells (fun _ => false) n=western n := by
    funext t j
    change (W51.ForcedPacked.rows (fun _ => false) n t).testBit j=(orbit n t).testBit j
    rw [packed]
  rw [eq] at paths
  refine ⟨paths,n,?_⟩
  intro j hj
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=n))
    (Nat.pow_le_pow_of_le (by decide) hj))

/-- Every finitely supported white-wall half has an exact natural
number representation for the complete future spacetime. -/
theorem represents (X : Nat → Nat → Bool) (finite : FiniteRow X)
    (ex : Evolves (fun _ => false) X) : ∃ n, ∀ t j, X t j=western n t j := by
  obtain ⟨K,endAt⟩ := finite
  let n := W51.SevenHistory.pack (X 0) K 0
  have bound : n<2^K := W51.SevenHistory.packed_bound _ _ _
  have initial (j : Nat) : X 0 j=western n 0 j := by
    by_cases low : j<K
    · have bit := W51.SevenHistory.packed_value (X 0) K 0 j low
      simpa only [n,western,orbit,Nat.zero_add] using bit.symm
    · rw [endAt j (by omega)]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_of_le (by decide) (by omega)))).symm
  have model := (integer_half n).1
  refine ⟨n,?_⟩
  intro t
  induction t with
  | zero => exact initial
  | succ t ih =>
    intro j
    cases j with
    | zero => rw [ex.1,model.1,ih 0,ih 1]
    | succ j => rw [ex.2,model.2,ih j,ih (j+1),ih (j+2)]

/-- The unrestricted canonical H2 is equivalent to an arithmetic
progression of iterates meeting an even integer for every seed and stride. -/
theorem h2_iff_even_iterate : H2 ↔ ∀ n a p : Nat, 2≤p → ∃ k, orbit n (a+k*p)%2=0 := by
  rw [h2_iff_every_progression]
  constructor
  · intro wall n a p hp
    obtain ⟨path,finite⟩ := integer_half n
    obtain ⟨k,off⟩ := wall (western n) finite path a p hp
    exact ⟨k,Nat.mod_two_eq_zero_iff_testBit_zero.mpr off⟩
  · intro evens X finite ex a p hp
    obtain ⟨n,same⟩ := represents X finite ex
    obtain ⟨k,even⟩ := evens n a p hp
    exact ⟨k,(same _ 0).trans (Nat.mod_two_eq_zero_iff_testBit_zero.mp even)⟩

#print axioms integer_half
#print axioms represents
#print axioms h2_iff_even_iterate
end W51.WhiteWallInteger
