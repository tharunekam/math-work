module

prelude
public import CoreFibModReflect
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core.FibModPeriod

/-- A single global period reduces any nonnegative index. -/
theorem reduce_period (f : Nat → Nat) (m n : Nat) (period : ∀ x, f (m+x)=f x) :
    f n = f (n%m) := by
  have it (q r : Nat) : f (r+m*q)=f r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show r+(m*q+m)=m+(r+m*q) by omega,period,ih]
  simpa only [Nat.mod_add_div] using it (n/m) (n%m)

theorem fib_parity (n : Nat) : fib n%2=0 ↔ n%3=0 := by
  have period (i : Nat) : fib (3+i)%2=fib i%2 := by
    have h:=shift 3 i
    change fib (3+i)%2=(3*fib i)%2 at h
    have one : Cong 2 (3*fib i) (1*fib i) := mul_cong (a:=3) (x:=1) rfl rfl
    rw [Nat.one_mul] at one
    exact h.trans one
  have h:= reduce_period (fun i=>fib i%2) 3 n period
  change fib n%2=fib (n%3)%2 at h
  rw [h]
  have low:=Nat.mod_lt n (by decide : 0<3)
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with z|z|z <;> rw [z] <;> decide

/-- Allowed ordinary indices after reflection and the three duplicate rows. -/
def Row (k i : Nat) : Prop :=
  i<12*k ∧ (i%2=0 ∨ i≤6*k) ∧ i≠6*k ∧ i≠2 ∧ i≠6*k+2

def Col (k i : Nat) : Prop := i≤3*k ∧ i≠2

private theorem collapse_row (k i : Nat) (hk : 0<k) (hi : i<12*k)
    (hp : i%2=0 ∨ i≤6*k) : ∃ r, Row k r ∧
    (r%3=0 ↔ i%3=0) ∧ Cong (fib (6*k)) (fib i) (fib r) := by
  cases Nat.decEq i (6*k) with
  | isTrue h =>
    subst i
    refine ⟨0,by unfold Row; omega,by omega,?_⟩
    change fib (6*k)%fib (6*k)=0%fib (6*k)
    simp
  | isFalse hm =>
    cases Nat.decEq i 2 with
    | isTrue h =>
      subst i
      exact ⟨1,by unfold Row;omega,by omega,rfl⟩
    | isFalse h2 =>
      cases Nat.decEq i (6*k+2) with
      | isTrue h =>
        subst i
        have p : Cong (fib (6*k)) (fib (6*k+2)) (fib (6*k+1)) :=
          (shift (6*k) 2).trans (by rw [show fib 2=1 by rfl,Nat.mul_one])
        /- The odd translated row m+1 reflects to m-1. -/
        refine ⟨6*k-1,by unfold Row;omega,by omega,?_⟩
        have q:=odd_reflect (3*k) (6*k+1) (by omega) (by omega)
        rw [show 2*(3*k)=6*k by omega,show 4*(3*k)-(6*k+1)=6*k-1 by omega] at q
        exact p.trans q.symm
      | isFalse hs => exact ⟨i,⟨hi,hp,hm,h2,hs⟩,Iff.rfl,rfl⟩

theorem row_representative (k s : Nat) (hk : 0<k) :
    ∃ i, Row k i ∧ (i%3=0 ↔ s%3=0) ∧ Cong (fib (6*k)) (fib s) (fib i) := by
  let r:=s%(12*k)
  have lt : r<12*k := Nat.mod_lt _ (by omega)
  have cp : Cong (fib (6*k)) (fib s) (fib r) := by
    apply reduce_period (fun i=>fib i%fib (6*k)) (12*k)
    intro i
    simpa only [show 4*(3*k)=12*k by omega,show 2*(3*k)=6*k by omega]
      using double_period (3*k) i
  have qr : r%3=s%3 := Nat.mod_mod_of_dvd _ ⟨4*k,by omega⟩
  suffices ∃ i, Row k i ∧ (i%3=0 ↔ r%3=0) ∧ Cong (fib (6*k)) (fib r) (fib i) by
    obtain ⟨i,hi,e,c⟩:=this
    exact ⟨i,hi,by rwa [←qr],cp.trans c⟩
  cases Nat.decLe r (6*k) with
  | isTrue low => exact collapse_row k r hk lt (Or.inr low)
  | isFalse high =>
    cases Nat.mod_two_eq_zero_or_one r with
    | inl even => exact collapse_row k r hk lt (Or.inl even)
    | inr odd =>
      have eqr:=odd_reflect (3*k) r (by omega) odd
      rw [show 4*(3*k)=12*k by omega,show 2*(3*k)=6*k by omega] at eqr
      obtain ⟨i,hi,e,c⟩:=collapse_row k (12*k-r) hk (by omega) (Or.inr (by omega))
      exact ⟨i,hi,e.trans (by omega),eqr.symm.trans c⟩

theorem col_representative (k t : Nat) (hk : 0<k) :
    ∃ i, Col k i ∧ (i%3=0 ↔ t%3=0) ∧ Cong (fib (6*k)) (fib t^2) (fib i^2) := by
  let r:=t%(6*k)
  have lt : r<6*k := Nat.mod_lt _ (by omega)
  have cp : Cong (fib (6*k)) (fib t^2) (fib r^2) := by
    apply reduce_period (fun i=>fib i^2%fib (6*k)) (6*k)
    intro i
    simpa only [show 2*(3*k)=6*k by omega] using square_period (3*k) i
  have qr : r%3=t%3 := Nat.mod_mod_of_dvd _ ⟨2*k,by omega⟩
  have low : ∃ a, a≤3*k ∧ (a%3=0 ↔ r%3=0) ∧ Cong (fib (6*k)) (fib r^2) (fib a^2) := by
    cases Nat.decLe r (3*k) with
    | isTrue h => exact ⟨r,h,Iff.rfl,rfl⟩
    | isFalse h =>
      have eqr:=square_reflect (3*k) r (by omega)
      rw [show 2*(3*k)=6*k by omega] at eqr
      exact ⟨6*k-r,by omega,by omega,eqr.symm⟩
  obtain ⟨a,al,e,c⟩:=low
  rw [qr] at e
  cases Nat.decEq a 2 with
  | isFalse h => exact ⟨a,⟨al,h⟩,e,cp.trans c⟩
  | isTrue h =>
    subst a
    exact ⟨1,by unfold Col;omega,(by decide : 1%3=0 ↔ 2%3=0).trans e,cp.trans c⟩

theorem represents_eligible (k h : Nat) (hk : 0<k) (eligible : Eligible h) :
    ∃ s t, Row k s ∧ Col k t ∧ (s%3≠0 ∨ t%3≠0) ∧
      Cong (fib (6*k)) h (fib s+fib t^2) := by
  obtain ⟨a,b,_,_,odd,sum⟩:=eligible
  obtain ⟨s,hs,sp,sc⟩:=row_representative k a hk
  obtain ⟨t,ht,tp,tc⟩:=col_representative k b hk
  refine ⟨s,t,hs,ht,?_,by rw [←sum]; exact add_cong sc tc⟩
  cases odd with
  | inl ha => exact Or.inl (fun z=>by have u:=(fib_parity a).2 (sp.mp z); omega)
  | inr hb => exact Or.inr (fun z=>by have u:=(fib_parity b).2 (tp.mp z); omega)

#print axioms fib_parity
#print axioms represents_eligible
end A154258.ResidueCertificate.Core.FibModPeriod
