module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

public section
namespace A154258.Multiplicity

theorem fib_odd_three_mul_add_one (i : ℕ) : Odd (Nat.fib (3*i+1)) := by
  rw [Nat.odd_iff]
  induction i with
  | zero => decide
  | succ i h =>
    let a := 3*i+1
    change Nat.fib a % 2 = 1 at h
    rw [show 3*(i+1)+1 = a+3 by dsimp [a]; omega]
    have h2 : Nat.fib (a+2) = Nat.fib a + Nat.fib (a+1) := Nat.fib_add_two
    have h3 : Nat.fib (a+3) = Nat.fib (a+1) + Nat.fib (a+2) := Nat.fib_add_two
    omega

theorem fib_le_two_pow (i : ℕ) : Nat.fib i ≤ 2^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    cases i with
    | zero => decide
    | succ i =>
      have h := @Nat.fib_le_fib_succ i
      have hr := @Nat.fib_add_two i
      rw [pow_succ]
      omega

/-- Every member of the finite family is an exact witness of the Sun equation
at its own sum. Its ordinary Fibonacci index has fixed odd-value parity. -/
def linearIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).image fun i => 3*(2*N+i)+1

def squareIndices (N : ℕ) : Finset ℕ :=
  (Finset.range N).image fun j => N+j+2

theorem linear_card (N : ℕ) : (linearIndices N).card = N := by
  unfold linearIndices
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range N
  · intro i j h
    omega

theorem square_card (N : ℕ) : (squareIndices N).card = N := by
  unfold squareIndices
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range N
  · intro i j h
    omega

theorem linear_bounds {s N : ℕ} (hs : s ∈ linearIndices N) :
    6*N < s ∧ s ≤ 9*N+2 ∧ Odd (Nat.fib s) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  have hi' := Finset.mem_range.mp hi
  exact ⟨by omega,by omega,fib_odd_three_mul_add_one _⟩

theorem square_bounds {t N : ℕ} (ht : t ∈ squareIndices N) :
    N < t ∧ 2*t ≤ 6*N+2 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  have hj' := Finset.mem_range.mp hj
  omega

theorem square_double_below_linear {N s t : ℕ} (hN : 2 ≤ N)
    (hs : s ∈ linearIndices N) (ht : t ∈ squareIndices N) : 2*t+1 ≤ s := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  omega

theorem linear_separated {N s u : ℕ} (hs : s ∈ linearIndices N) (hu : u ∈ linearIndices N) :
    s=u ∨ s+2≤u ∨ u+2≤s := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
  omega

end A154258.Multiplicity

#print axioms A154258.Multiplicity.fib_odd_three_mul_add_one
#print axioms A154258.Multiplicity.fib_le_two_pow
#print axioms A154258.Multiplicity.linear_card
#print axioms A154258.Multiplicity.square_card
#print axioms A154258.Multiplicity.linear_bounds
#print axioms A154258.Multiplicity.square_bounds
