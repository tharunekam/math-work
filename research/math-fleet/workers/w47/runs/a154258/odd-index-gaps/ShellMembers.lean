import OddIndexGaps

namespace A154258.ShellMembers

open Nat A154258.OddIndexGaps

private theorem period_three (n : ℕ) : fib (n+3)%2=fib n%2 := by
  have h : fib (n+3) = fib n + 2*fib (n+1) := by
    rw [show fib (n+3) = fib (n+1)+fib (n+2) from fib_add_two (n := n+1),fib_add_two]
    omega
  rw [h,Nat.add_mul_mod_self_left]

theorem fib_even_iff : ∀ n : ℕ, fib n%2=0 ↔ n%3=0
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n+3 => by rw [period_three,Nat.add_mod_right]; exact fib_even_iff n

theorem from_indices (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hp : s%3 ≠ 0 ∨ t%3 ≠ 0) : IsShift (fib s + fib t^2) := by
  refine ⟨s,t,hs,ht,?_,rfl⟩
  rcases hp with hl | hr
  · left
    have h : fib s%2 ≠ 0 := fun h => hl ((fib_even_iff _).1 h)
    omega
  · right
    have h : fib t%2 ≠ 0 := fun h => hr ((fib_even_iff _).1 h)
    omega

theorem single_plus_one (s : ℕ) (hs : 2 ≤ s) : IsShift (fib s+1) := by
  simpa using from_indices s 2 hs (by decide) (Or.inr (by decide))

theorem dual (n : ℕ) :
    fib (2*n+13)+fib (n+5)^2 = fib (2*n+11)+fib (n+7)^2 := by
  rw [show 2*n+13=2*(n+6)+1 by omega,
      show 2*n+11=2*(n+5)+1 by omega, fib_two_mul_add_one, fib_two_mul_add_one]
  ring

theorem even_members (n : ℕ) :
    ∀ z ∈ [fib (2*n+12)+fib (n+4)^2, fib (2*n+12)+fib (n+5)^2,
      fib (2*n+7)+fib (n+7)^2, fib (2*n+9)+fib (n+7)^2, fib (2*n+13)+1], IsShift z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · apply from_indices <;> omega
  · apply from_indices <;> omega
  · apply from_indices <;> omega
  · apply from_indices <;> omega
  · apply single_plus_one
    omega

theorem odd_members (n : ℕ) :
    ∀ z ∈ [fib (2*n+13)+fib (n+5)^2, fib (2*n+13)+fib (n+6)^2,
      fib (2*n+12)+fib (n+7)^2], IsShift z := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · by_cases h : (2*n+13)%3 ≠ 0 ∨ (n+5)%3 ≠ 0
    · exact from_indices _ _ (by omega) (by omega) h
    · rw [dual]
      apply from_indices <;> omega
  · apply from_indices <;> omega
  · apply from_indices <;> omega

#print axioms from_indices
#print axioms even_members
#print axioms odd_members

end A154258.ShellMembers
