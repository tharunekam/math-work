import Mathlib.Data.Nat.Fib.Basic
import CollisionMultiplicity
import CollisionParity

namespace A154258.NatFibCollision

open A154258.CollisionFacts A154258.CollisionClassification A154258.CollisionBoundary
open A154258.CollisionMultiplicity

theorem fib_eq : ∀ n : Nat, CollisionFacts.fib n=Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by rw [step, Nat.fib_add_two, fib_eq n, fib_eq (n+1)]

theorem shift_eq (s t : Nat) : shift s t=Nat.fib s + Nat.fib t^2 := by
  unfold shift CollisionFacts.sq
  rw [fib_eq, fib_eq, pow_two]

theorem parity_eq (s t : Nat) :
    admissible s t ↔ Nat.fib s%2=1 ∨ Nat.fib t%2=1 := by
  unfold admissible
  rw [fib_eq, fib_eq]

/-- The nine boundary edges and two infinite families classify every oriented collision. -/
theorem oriented_exact {s t b u : Nat} (hs : 2≤s) (hu : 2≤u) (ht : u<t) :
    Nat.fib s+Nat.fib t^2=Nat.fib b+Nat.fib u^2 ↔ small s t b u ∨ largeShape s t b u := by
  rw [← shift_eq, ← shift_eq]
  exact oriented_iff hs hu ht

/-- Reversing the order is allowed. The admissible edge list has six boundary pairs. -/
theorem admissible_exact {s t b u : Nat} (hs : 2≤s) (ht : 2≤t) (hb : 2≤b) (hu : 2≤u)
    (distinct : s≠b ∨ t≠u) :
    (Nat.fib s+Nat.fib t^2=Nat.fib b+Nat.fib u^2 ∧
      (Nat.fib s%2=1 ∨ Nat.fib t%2=1) ∧ (Nat.fib b%2=1 ∨ Nat.fib u%2=1)) ↔
    partners s t b u := by
  rw [← shift_eq, ← shift_eq, ← parity_eq, ← parity_eq]
  exact unordered hs ht hb hu distinct

theorem boundary_shifts {s t b u : Nat} (h : goodSmall s t b u) :
    let z := Nat.fib s+Nat.fib t^2
    z=9 ∨ z=14 ∨ z=17 ∨ z=22 ∨ z=30 ∨ z=59 := by
  dsimp only
  rw [← shift_eq]
  exact finite_shifts h

/-- Each fixed prime can occur with at most two admissible index pairs in any representation. -/
theorem fixed_prime_at_most_two {p n s t b u c v : Nat} (hs : 2≤s) (ht : 2≤t)
    (hb : 2≤b) (hu : 2≤u) (hc : 2≤c) (hv : 2≤v)
    (first : p+(Nat.fib s+Nat.fib t^2)=n) (second : p+(Nat.fib b+Nat.fib u^2)=n)
    (third : p+(Nat.fib c+Nat.fib v^2)=n)
    (a : Nat.fib s%2=1 ∨ Nat.fib t%2=1) (d : Nat.fib b%2=1 ∨ Nat.fib u%2=1)
    (e : Nat.fib c%2=1 ∨ Nat.fib v%2=1)
    (ne₁ : s≠b ∨ t≠u) (ne₂ : s≠c ∨ t≠v) : b=c ∧ u=v := by
  apply unique_partner ((admissible_exact hs ht hb hu ne₁).1 ⟨Nat.add_left_cancel (first.trans second.symm),a,d⟩)
  exact (admissible_exact hs ht hc hv ne₂).1 ⟨Nat.add_left_cancel (first.trans third.symm),a,e⟩

theorem large_a_even {s t : Nat} (hs : s+1=2*t) (ht : 2≤t) :
    (Nat.fib s+Nat.fib t^2)%2=0 ↔ t%3=1 := by
  rw [← shift_eq]
  exact (CollisionParity.large_a (b := 2*t) (u := t-2) hs rfl (Nat.sub_add_cancel ht)).2

theorem large_b_even {s t : Nat} (hs : s+3=2*t) (ht : 2≤t) (res : t%3=1) :
    (Nat.fib s+Nat.fib t^2)%2=0 := by
  rw [← shift_eq]
  exact (CollisionParity.large_b (b := 2*t-1) (u := t-2) hs (by omega) (Nat.sub_add_cancel ht)).2 res

#print axioms large_a_even
#print axioms large_b_even
#print axioms oriented_exact
#print axioms admissible_exact
#print axioms boundary_shifts
#print axioms fixed_prime_at_most_two
end A154258.NatFibCollision
