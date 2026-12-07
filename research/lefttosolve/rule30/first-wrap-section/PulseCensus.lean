prelude
import SectionPulse
import SectionDensity
import RecordBlockFilter

namespace Rule30PulseCensus
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front)
open Rule30DyadicCoordinates (record)
open Rule30RecordSampling (Complements)
open Rule30RecordBlockFilter (wordMatch reject per mass)
open Rule30WrapPhase (weight total)
open Rule30PairedRecords (Agrees)

def pattern (j : Nat) : Bool := decide (j=0)

def screen (bits : Nat→Nat→Bool) (r d : Nat) : Nat→Nat→Bool
  | 0,_=>true
  | s+1,t=>reject (screen bits r d s) (wordMatch bits (r+s*d) pattern d) t

theorem screen_period (bits : Nat→Nat→Bool) (law : Complements bits) (r d s : Nat) :
    per (screen bits r d s) (r+s*d) := by
  induction s with
  | zero=>intro t;rfl
  | succ s ih=>
    have hi:=Rule30RecordBlockFilter.per_extend _ (r+s*d) d ih
    have lo:=Rule30RecordBlockFilter.match_period bits law (r+s*d) pattern d
    intro t
    rw [Nat.succ_mul]
    change (_ && !_) = (_ && !_)
    rw [←Nat.add_assoc r,hi,lo]

private theorem ones (N : Nat) : total (fun _=>weight true) N=N := by
  induction N with | zero=>rfl | succ N ih=>rw [total,ih];rfl

theorem screen_mass (bits : Nat→Nat→Bool) (law : Complements bits) (r d s : Nat) :
    mass (screen bits r d s) (r+s*d)=(2^d-1)^s*2^r := by
  induction s with
  | zero=>simpa only [Nat.zero_mul,Nat.add_zero,Nat.pow_zero,Nat.one_mul,mass,screen] using (ones (2^r))
  | succ s ih=>
    rw [Nat.succ_mul]
    change mass (reject (screen bits r d s) (wordMatch bits (r+s*d) pattern d)) (r+(s*d+d))=_
    rw [←Nat.add_assoc,Rule30RecordBlockFilter.rest _ law _ _ (screen_period bits law r d s),ih,Nat.pow_succ]
    exact (Nat.mul_left_comm _ _ _).trans (Nat.mul_assoc _ _ _).symm

def observed (x : Nat→Int→Bool) (a d rank t : Nat) : Bool :=
  let e:=record x (2^rank)
  front x (e:Int) (a+t+d+e/2)

private theorem flips (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (a d : Nat) : Complements (observed x a d) := by
  intro rank t
  dsimp only [observed]
  rw [show a+(t+2^rank)+d+record x (2^rank)/2=(a+t+d+record x (2^rank)/2)+2^rank by omega]
  exact Rule30DyadicCoordinates.record_flip x ux seed _ (Nat.two_pow_pos _) _

private theorem read_even (x : Nat→Int→Bool) (a d rank t z : Nat)
    (h : record x (2^rank)=2*z) :
    observed x a d rank t=Rule30DiagonalReturn.even x (a+t+d) z := by
  simp [observed,h,Rule30DiagonalReturn.even]

private theorem allowed (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (a n r z s t : Nat) (age : z+s*(n+1)≤a+t+1)
    (consec : ∀j,j<s*(n+1)→record x (2^(r+j))=2*(z+j))
    (left : Agrees x (a+t+1)) (right : Agrees x (a+t+(n+1)+1)) :
    screen (observed x a (n+1)) r (n+1) s t=true := by
  induction s with
  | zero=>rfl
  | succ s ih=>
    have len:s*(n+1)+(n+1)=(s+1)*(n+1):=(Nat.succ_mul _ _).symm
    have old:=ih (by omega) (fun j hj=>consec j (by omega))
    change (_ && !_) = true
    rw [Bool.and_eq_true]
    refine ⟨old,?_⟩
    cases m:wordMatch (observed x a (n+1)) (r+s*(n+1)) pattern (n+1) t with
    | false=>rfl
    | true=>
      let p:=s*(n+1)
      have match_:= (Rule30RecordBlockFilter.match_iff _ _ _ _ _).mp m
      have obs (j : Nat) (hj:j<n+1) :
          Rule30DiagonalReturn.even x (a+t+(n+1)) (z+p+j)=pattern j := by
        have eqj:=consec (p+j) (by dsimp [p];omega)
        have rel:=read_even x a (n+1) (r+(p+j)) t (z+(p+j)) eqj
        have calcj:=match_ j hj
        change observed x a (n+1) (r+p+j) t=pattern j at calcj
        rw [Nat.add_assoc,rel] at calcj
        simpa only [Nat.add_assoc] using calcj
      have src:=obs 0 (by omega)
      simp only [Nat.add_zero,pattern,decide_true] at src
      obtain ⟨i,lo,hi,black⟩:=Rule30SectionPulse.pair_gap x ux seed (a+t) n (z+p)
        (by dsimp [p];omega) left right src
      have shift:i=z+p+(i-(z+p)):=by omega
      have denied:=obs (i-(z+p)) (by omega)
      rw [←shift,black] at denied
      simp [pattern,show i-(z+p)≠0 by omega] at denied

def pairMark (x : Nat→Int→Bool) (d m : Nat) :=
  Rule30SectionDensity.correct x m && Rule30SectionDensity.correct x (m+d)

theorem bound (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (a n r z s : Nat) (age : z+s*(n+1)≤a+1)
    (consec : ∀j,j<s*(n+1)→record x (2^(r+j))=2*(z+j)) :
    total (fun t=>weight (pairMark x (n+1) (a+t))) (2^(r+s*(n+1)))≤
      (2^(n+1)-1)^s*2^r := by
  let bits:=observed x a (n+1)
  have ta:∀N,total (fun t=>weight (pairMark x (n+1) (a+t))) N≤
      total (fun t=>weight (screen bits r (n+1) s t)) N:=by
    intro N
    induction N with
    | zero=>exact Nat.zero_le _
    | succ N ih=>
      apply Nat.add_le_add ih
      change weight (pairMark x (n+1) (a+N))≤weight (screen bits r (n+1) s N)
      cases c:pairMark x (n+1) (a+N)
      · exact Nat.zero_le _
      · unfold pairMark at c
        rw [Bool.and_eq_true] at c
        obtain ⟨l,h⟩:=c
        have clear:=allowed x ux seed a n r z s N (by omega) consec (beq_iff_eq.mp l) (beq_iff_eq.mp h)
        change weight true≤weight (screen (observed x a (n+1)) r (n+1) s N)
        rw [clear]
        exact Nat.le_refl _
  rw [←screen_mass bits (flips x ux seed a (n+1)) r (n+1) s]
  exact ta _

end Rule30PulseCensus
#print axioms Rule30PulseCensus.screen_mass
#print axioms Rule30PulseCensus.bound
