import FourLarge

set_option autoImplicit false
namespace A154258.Five
open Nat

private theorem odd_of_mod {a : ℕ} (h : a%2=1) : Odd a := ⟨a/2,by omega⟩

private theorem odd_square_sum {a b : ℕ} (h : (a+b^2)%2=1) : Odd a ∨ Odd b := by
  by_cases ha : a%2=1
  · exact Or.inl (odd_of_mod ha)
  right
  apply odd_of_mod
  by_contra bad
  have za : a%2=0 := by omega
  have zb : b%2=0 := by omega
  rw [Nat.add_mod a (b^2) 2,pow_two,Nat.mul_mod b b 2,za,zb] at h <;> omega

private theorem square_base {t : ℕ} (ht : 4≤t) (ho : Odd (fib t)) : Eligible (fib t^2) := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, t=u+2 := ⟨t-2,by omega⟩
  have recurrence : fib (u+2)=fib u+fib (u+1) := Nat.fib_add_two
  have e : 2*fib (u+2)-fib (u+1)=fib (u+2)+fib u := by omega
  have identity : fib (2*(u+1))+fib u^2=fib (u+2)^2 := by
    rw [Nat.fib_two_mul,e,recurrence]
    ring
  have p : fib (u+2)%2=1 := by obtain ⟨k,hk⟩ := ho; omega
  have p2 : fib (u+2)^2%2=1 := by
    rw [pow_two,Nat.mul_mod (fib (u+2)) (fib (u+2)) 2,p]
  refine ⟨2*(u+1),u,by omega,by omega,odd_square_sum ?_,identity⟩
  rwa [identity]

private theorem odd_square_four {t : ℕ} (ht : 4≤t) (ho : Odd (fib t)) :
    ∀ i, i<4 → Eligible (fib t^2+i) := by
  intro i hi
  interval_cases i
  · exact square_base ht ho
  · exact ⟨2,t,by decide,by omega,Or.inr ho,show 1+fib t^2=fib t^2+1 by omega⟩
  · exact ⟨3,t,by decide,by omega,Or.inr ho,show 2+fib t^2=fib t^2+2 by omega⟩
  · exact ⟨4,t,by decide,by omega,Or.inr ho,show 3+fib t^2=fib t^2+3 by omega⟩

private theorem fib_mod_two : (n : ℕ) → (fib n%2=1 ↔ ¬3∣n)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n+3 => by
    have step : fib (n+3)=fib (n+1)+fib (n+2) := Nat.fib_add_two
    have prev : fib (n+2)=fib n+fib (n+1) := Nat.fib_add_two
    calc
      fib (n+3)%2=1 ↔ fib n%2=1 := by omega
      _ ↔ ¬3∣n := fib_mod_two n
      _ ↔ ¬3∣(n+3) := by omega

theorem four_eligible_iff (x : ℕ) :
    (∀ i, i<4 → Eligible (x+i)) ↔
      x=2 ∨ x=3 ∨ x=4 ∨ ∃ t, 4≤t ∧ ¬3∣t ∧ x=fib t^2 := by
  constructor
  · intro all
    rcases four_forward all with h | h | h | ⟨t,ht,⟨k,hk⟩,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨t,ht,(fib_mod_two t).mp (by omega),h⟩))
  · intro alt i hi
    rcases alt with h | h | h | ⟨t,ht,hn,rfl⟩
    · exact eligible_small (by omega) (by omega)
    · exact eligible_small (by omega) (by omega)
    · exact eligible_small (by omega) (by omega)
    · exact odd_square_four ht (odd_of_mod ((fib_mod_two t).mpr hn)) i hi

#print axioms four_eligible_iff
end A154258.Five
