module

prelude
public import CoreFibModRepresentatives
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core.FibModPeriod

theorem add_fib (a b : Nat) :
    fib (a+b+1) = fib (a+1)*fib (b+1) + fib a*fib b := by
  suffices ∀ j, (fib (a+j+1) = fib (a+1)*fib (j+1) + fib a*fib j) ∧
      (fib (a+(j+1)+1) = fib (a+1)*fib (j+2) + fib a*fib (j+1)) from (this b).1
  intro j
  induction j with
  | zero =>
    constructor
    · change fib (a+1)=fib (a+1)*1+fib a*0
      simp
    · change fib (a+2)=fib (a+1)*1+fib a*1
      rw [recur,Nat.mul_one,Nat.mul_one,Nat.add_comm]
  | succ j h =>
    refine ⟨h.2,?_⟩
    change fib ((a+j+1)+2) = fib (a+1)*fib ((j+1)+2)+fib a*fib (j+2)
    have h2 : fib (a+j+1+1)=fib (a+1)*fib (j+2)+fib a*fib (j+1) := h.2
    rw [recur (a+j+1),h.1,h2,recur (j+1),recur j]
    simp only [Nat.mul_add]
    omega

theorem lone_square (n : Nat) : fib (n+2)^2 = fib (2*n+2) + fib n^2 := by
  have h:=add_fib n (n+1)
  rw [show n+(n+1)+1=2*n+2 by omega] at h
  rw [h,recur n,Nat.pow_two,Nat.pow_two]
  simp only [Nat.mul_add,Nat.add_mul]
  omega

def SafePair (k i j : Nat) : Prop :=
  Row k i ∧ Col k j ∧ (i%3≠0 ∨ j%3≠0) ∧ i≠0 ∧ (j=0 → i≠4 ∧ i≠5)

theorem safe_representatives (k h : Nat) (hk : 0<k) (eligible : Eligible h) :
    ∃ i j, SafePair k i j ∧ Cong (fib (6*k)) h (fib i+fib j^2) := by
  obtain ⟨s,t,hs,ht,st,c⟩:=represents_eligible k h hk eligible
  cases Nat.decEq s 0 with
  | isTrue z =>
    subst s
    obtain ⟨ht,h2⟩:=ht
    have non : t%3≠0 := by rcases st with a|a <;> omega
    cases Nat.decEq t 1 with
    | isTrue h1 =>
      subst t
      exact ⟨1,0,by unfold SafePair Row Col;omega,c⟩
    | isFalse h1 =>
      have ht4 : 4≤t := by omega
      let v:=2*t-2
      let u:=t-2
      have rv : Row k v := by unfold Row;dsimp [v];omega
      have eq : fib 0+fib t^2=fib v+fib u^2 := by
        change 0+fib t^2=fib v+fib u^2
        rw [Nat.zero_add]
        have q:=lone_square u
        rwa [show u+2=t by dsimp [u];omega,show 2*u+2=v by dsimp [v,u];omega] at q
      cases Nat.decEq u 2 with
      | isTrue two =>
        have vv : v=6 := by dsimp [u] at two;dsimp [v];omega
        rw [two] at eq
        refine ⟨v,1,⟨rv,by unfold Col;omega,Or.inr (by decide),by omega,by omega⟩,?_⟩
        rw [eq] at c
        exact c
      | isFalse two =>
        refine ⟨v,u,⟨rv,by unfold Col;dsimp [u];omega,?_,?_,?_⟩,?_⟩
        · dsimp [v,u]; omega
        · dsimp [v]; omega
        · dsimp [u]; omega
        · rwa [eq] at c
  | isFalse nz =>
    cases Nat.decEq t 0 with
    | isFalse nt => exact ⟨s,t,⟨hs,ht,st,nz,by omega⟩,c⟩
    | isTrue z =>
      subst t
      cases Nat.decEq s 4 with
      | isTrue four =>
        subst s
        exact ⟨3,1,by unfold SafePair Row Col;omega,c⟩
      | isFalse four =>
        cases Nat.decEq s 5 with
        | isTrue five =>
          subst s
          exact ⟨1,3,by unfold SafePair Row Col;omega,c⟩
        | isFalse five => exact ⟨s,0,⟨hs,ht,st,nz,fun _=>⟨four,five⟩⟩,c⟩

#print axioms lone_square
#print axioms safe_representatives

end A154258.ResidueCertificate.Core.FibModPeriod
