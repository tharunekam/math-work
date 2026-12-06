import FiveCensus
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace A154258.Five

open Nat

/-- Any genuine shift, allowing either parity of each Fibonacci value. -/
def Shift (n : ℕ) : Prop := ∃ s t : ℕ, 1<s ∧ 1<t ∧ fib s + fib t ^ 2 = n

/-- The upstream shift condition, including the odd Fibonacci summand requirement. -/
def Eligible (n : ℕ) : Prop := ∃ s t : ℕ, 1<s ∧ 1<t ∧
  (Odd (fib s) ∨ Odd (fib t)) ∧ fib s + fib t ^ 2 = n

theorem Eligible.shift {n : ℕ} (h : Eligible n) : Shift n := by
  obtain ⟨s,t,hs,ht,_,eq⟩ := h
  exact ⟨s,t,hs,ht,eq⟩

theorem ordinary_mem {s : ℕ} (hs : 1<s) (bound : fib s ≤ 1003) : fib s ∈ ordinary := by
  have hi : s≤16 := by
    by_contra! bad
    have hm := Nat.fib_mono (show 17≤s by omega)
    change 1597 ≤ fib s at hm
    omega
  interval_cases s <;> decide

theorem squared_mem {t : ℕ} (ht : 1<t) (bound : fib t^2 ≤ 1003) : fib t^2 ∈ squares := by
  have hi : t≤8 := by
    by_contra! bad
    have hm := Nat.fib_mono (show 9≤t by omega)
    change 34 ≤ fib t at hm
    have hp : 1156 ≤ fib t^2 := by
      simpa only [pow_two] using Nat.mul_le_mul hm hm
    omega
  interval_cases t <;> decide

theorem bounded_starts {x : ℕ} (hx : x<1000) (h : ∀ i, i<5 → Shift (x+i)) :
    x=2 ∨ x=3 := by
  apply only_starts
  intro i hi
  obtain ⟨s,t,hs,ht,eq⟩ := h i hi
  rw [← eq]
  exact mem_shifts (ordinary_mem hs (by omega)) (squared_mem ht (by omega))

theorem eligible_small {n : ℕ} (hlo : 2≤n) (hhi : n≤7) : Eligible n := by
  interval_cases n
  · exact ⟨2,2,by decide,by decide,Or.inl ⟨0,rfl⟩,by decide⟩
  · exact ⟨3,2,by decide,by decide,Or.inr ⟨0,rfl⟩,by decide⟩
  · exact ⟨4,2,by decide,by decide,Or.inr ⟨0,rfl⟩,by decide⟩
  · exact ⟨2,3,by decide,by decide,Or.inl ⟨0,rfl⟩,by decide⟩
  · exact ⟨5,2,by decide,by decide,Or.inr ⟨0,rfl⟩,by decide⟩
  · exact ⟨4,3,by decide,by decide,Or.inl ⟨1,rfl⟩,by decide⟩

theorem bounded_iff {x : ℕ} (hx : x<1000) :
    (∀ i, i<5 → Eligible (x+i)) ↔ x=2 ∨ x=3 := by
  constructor
  · intro h
    exact bounded_starts hx fun i hi => (h i hi).shift
  · intro e i hi
    exact eligible_small (by omega) (by omega)

#print axioms bounded_starts
#print axioms eligible_small
#print axioms bounded_iff

end A154258.Five
