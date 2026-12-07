prelude
import Init.Omega

namespace Rule30RenewalCode

/-- Number of prefixes that start with a black cell and have successive black cells two or three apart. -/
def count : Nat→Nat
  | 0=>1 | 1=>1 | 2=>1
  | n+3=>count (n+1)+count n

def code (w : Nat→Bool) (i : Nat) : Nat→Nat
  | 0=>0 | 1=>0 | 2=>0
  | n+3=>if w (i+2) then code w (i+2) (n+1) else count (n+1)+code w (i+3) n

def read : Nat→Nat→Nat→Bool
  | 0,_,_=>false
  | 1,_,j=>decide (j=0)
  | 2,_,j=>decide (j=0)
  | n+3,c,j=>if j=0 then true else if j=1 then false else if c<count (n+1)
    then read (n+1) c (j-2) else if j=2 then false else read n (c-count (n+1)) (j-3)

theorem code_lt (w : Nat→Bool) : ∀n i,code w i n<count n
  | 0,_=>by change 0<1;decide
  | 1,_=>by change 0<1;decide
  | 2,_=>by change 0<1;decide
  | n+3,i=>by
    have a:=code_lt w (n+1) (i+2)
    have b:=code_lt w n (i+3)
    rw [code,count];split <;> omega

structure Law (w : Nat→Bool) (i n : Nat) : Prop where
  white : ∀t,i≤t→t<i+n→w t=true→w (t+1)=false
  black : ∀t,i≤t→t<i+n→w t=true→w (t+2)=false→w (t+3)=true

private theorem restrict (w : Nat→Bool) (i n j k : Nat) (old : Law w i n)
    (lo : i≤j) (hi : j+k≤i+n) : Law w j k where
  white t b c := old.white t (by omega) (by omega)
  black t b c := old.black t (by omega) (by omega)

/-- The code uniquely recovers every bit of a valid prefix on the stated interval. -/
theorem code_read (w : Nat→Bool) : ∀n i,Law w i n→w i=true→∀j,j<n→read n (code w i n) j=w (i+j)
  | 0,_,_,_,_,h=>by omega
  | 1,i,_,on,j,h=>by
    have z:j=0:=by omega
    subst j
    simpa [read] using on.symm
  | 2,i,law,on,j,h=>by
    by_cases z:j=0
    · subst j;simpa [read] using on.symm
    · have one:j=1:=by omega
      subst j
      simpa [read] using (law.white i (Nat.le_refl i) (by omega) on).symm
  | n+3,i,law,on,j,h=>by
    by_cases z:j=0
    · subst j;simpa [read] using on.symm
    by_cases one:j=1
    · subst j;simpa [read] using (law.white i (Nat.le_refl i) (by omega) on).symm
    cases hit:w (i+2)
    · have on3:=law.black i (Nat.le_refl i) (by omega) on hit
      have nxt:=restrict w i (n+3) (i+3) n law (by omega) (by omega)
      have no:¬count (n+1)+code w (i+3) n<count (n+1):=by omega
      simp only [code,hit,Bool.false_eq_true,if_false,read,z,one,no]
      by_cases two:j=2
      · subst j;simpa only [if_true] using hit.symm
      · have later:=code_read w n (i+3) nxt on3 (j-3) (by omega)
        simpa only [two,if_false,show count (n+1)+code w (i+3) n-count (n+1)=code w (i+3) n by omega,show i+3+(j-3)=i+j by omega] using later
    · have nxt:=restrict w i (n+3) (i+2) (n+1) law (by omega) (by omega)
      have later:=code_read w (n+1) (i+2) nxt hit (j-2) (by omega)
      simpa only [code,hit,if_true,read,z,if_false,one,code_lt,show i+2+(j-2)=i+j by omega] using later

end Rule30RenewalCode
#print axioms Rule30RenewalCode.code_lt
#print axioms Rule30RenewalCode.code_read
