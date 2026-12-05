prelude
import ShiftRecurrence
import Init.Data.AC

namespace A154258.CollisionFacts

open A154258.ShiftRecurrence

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

theorem step (n : Nat) : fib (n+2)=fib n+fib (n+1) := rfl

theorem pos_succ (n : Nat) : 0<fib (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [step]; omega

theorem pos {n : Nat} (hn : 0<n) : 0<fib n := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  exact pos_succ j

theorem mono_step (n : Nat) : fib n≤fib (n+1) := by
  cases n with
  | zero => decide
  | succ n => rw [step]; omega

theorem mono {m n : Nat} (h : m≤n) : fib m≤fib n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (mono_step _)

theorem strict {m n : Nat} (hm : 2≤m) (h : m<n) : fib m<fib n := by
  obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
  have a := pos_succ j
  have b : fib (j+3)=fib (j+1)+fib (j+2) := step (j+1)
  have c := mono (show j+3≤n by omega)
  omega

theorem index_lt {m n : Nat} (h : fib m<fib n) : m<n := by
  by_cases H : m<n
  · exact H
  · have := mono (show n≤m by omega)
    omega

theorem index_eq {m n : Nat} (hm : 2≤m) (hn : 2≤n) (h : fib m=fib n) : m=n := by
  have a : ¬m<n := fun e => (Nat.ne_of_lt (strict hm e)) h
  have b : ¬n<m := fun e => (Nat.ne_of_lt (strict hn e)) h.symm
  omega

def sq (n : Nat) := fib n*fib n

theorem sq_mono {m n : Nat} (h : m≤n) : sq m≤sq n := Nat.mul_le_mul (mono h) (mono h)

theorem sq_strict {m n : Nat} (hm : 2≤m) (h : m<n) : sq m<sq n := by
  have a := strict hm h
  have b:=Nat.mul_lt_mul_of_pos_left a (pos (show 0<m by omega))
  have c:=Nat.mul_le_mul (Nat.le_of_lt a) (Nat.le_refl (fib n))
  unfold sq
  omega

theorem sq_index_eq {m n : Nat} (hm : 2≤m) (hn : 2≤n) (h : sq m=sq n) : m=n := by
  have a : ¬m<n := fun e => (Nat.ne_of_lt (sq_strict hm e)) h
  have b : ¬n<m := fun e => (Nat.ne_of_lt (sq_strict hn e)) h.symm
  omega

theorem two (n : Nat) :
    fib (2*n+1)=fib n*fib n+fib (n+1)*fib (n+1) ∧
    fib (2*n+2)=2*(fib n*fib (n+1))+fib (n+1)*fib (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    have c : fib (2*n+3)=fib (2*n+1)+fib (2*n+2) := step _
    have d : fib (2*n+4)=fib (2*n+2)+fib (2*n+3) := step _
    rw [show 2*(n+1)+1=2*n+3 by omega,show 2*(n+1)+2=2*n+4 by omega]
    rw [d,c,a,b,step n]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm (fib (n+1)) (fib n)]
    omega

private theorem form (a b c d x y : Nat) :
    (a*x+b*y)*(c*x+d*y)=(a*c)*(x*x)+(a*d+b*c)*(x*y)+(b*d)*(y*y) := by
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

private theorem products (k i j : Nat) :
    fib (k+i)*fib (k+j)=
    ((coefficients i).1*(coefficients j).1)*(fib k*fib k)+
    ((coefficients i).1*(coefficients j).2+(coefficients i).2*(coefficients j).1)*(fib k*fib (k+1))+
    ((coefficients i).2*(coefficients j).2)*(fib (k+1)*fib (k+1)) := by
  rw [(translate fib step k i).1,(translate fib step k j).1]
  exact form _ _ _ _ _ _

private theorem doubleOffset (k j : Nat) :
    fib (2*k+1+j)=(coefficients j).1*(fib k*fib k+fib (k+1)*fib (k+1))+
      (coefficients j).2*(2*(fib k*fib (k+1))+fib (k+1)*fib (k+1)) := by
  rw [←(two k).1,←(two k).2]
  exact (translate fib step (2*k+1) j).1

theorem profile (k : Nat) :
    fib (2*k+11)=sq (k+6)+sq (k+5) ∧
    sq (k+6)=fib (2*k+10)+sq (k+4) ∧
    sq (k+6)=sq (k+5)+fib (2*k+9)+fib (k+5)*fib (k+2) ∧
    sq (k+5)=fib (2*k+8)+sq (k+3) ∧
    fib (2*k+10)=2*sq (k+5)+fib (k+5)*fib (k+2) ∧
    sq (k+5)=sq (k+4)+fib (2*k+7)+fib (k+4)*fib (k+1) ∧
    fib (2*k+9)=sq (k+5)+sq (k+4) := by
  have h66 := products k 6 6
  change fib (k+6)*fib (k+6)=25*(fib k*fib k)+80*(fib k*fib (k+1))+64*(fib (k+1)*fib (k+1)) at h66
  have h55 := products k 5 5
  change fib (k+5)*fib (k+5)=9*(fib k*fib k)+30*(fib k*fib (k+1))+25*(fib (k+1)*fib (k+1)) at h55
  have h44 := products k 4 4
  change fib (k+4)*fib (k+4)=4*(fib k*fib k)+12*(fib k*fib (k+1))+9*(fib (k+1)*fib (k+1)) at h44
  have h33 := products k 3 3
  change fib (k+3)*fib (k+3)=1*(fib k*fib k)+4*(fib k*fib (k+1))+4*(fib (k+1)*fib (k+1)) at h33
  have h52 := products k 5 2
  change fib (k+5)*fib (k+2)=3*(fib k*fib k)+8*(fib k*fib (k+1))+5*(fib (k+1)*fib (k+1)) at h52
  have h41 := products k 4 1
  change fib (k+4)*fib (k+1)=0*(fib k*fib k)+2*(fib k*fib (k+1))+3*(fib (k+1)*fib (k+1)) at h41
  have q7 := doubleOffset k 6
  change fib (2*k+7)=5*(fib k*fib k+fib (k+1)*fib (k+1))+
    8*(2*(fib k*fib (k+1))+fib (k+1)*fib (k+1)) at q7
  have q8 := doubleOffset k 7
  change fib (2*k+8)=8*(fib k*fib k+fib (k+1)*fib (k+1))+
    13*(2*(fib k*fib (k+1))+fib (k+1)*fib (k+1)) at q8
  have q9 := doubleOffset k 8
  change fib (2*k+9)=13*(fib k*fib k+fib (k+1)*fib (k+1))+
    21*(2*(fib k*fib (k+1))+fib (k+1)*fib (k+1)) at q9
  have q10 := doubleOffset k 9
  change fib (2*k+10)=21*(fib k*fib k+fib (k+1)*fib (k+1))+
    34*(2*(fib k*fib (k+1))+fib (k+1)*fib (k+1)) at q10
  have q11 := doubleOffset k 10
  change fib (2*k+11)=34*(fib k*fib k+fib (k+1)*fib (k+1))+
    55*(2*(fib k*fib (k+1))+fib (k+1)*fib (k+1)) at q11
  unfold sq
  omega

#print axioms profile
end A154258.CollisionFacts

