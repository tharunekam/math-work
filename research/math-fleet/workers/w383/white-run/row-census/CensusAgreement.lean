import RowCensus

namespace Rule30RowCensus
open Rule30WhitePopulation Rule30AdaptiveRun

private theorem tally_cons (f : Nat→Bool) (n : Nat) :
    tally f (n+1)=(if f 0 then 1 else 0)+tally (fun j=>f (j+1)) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    change tally f (n+1)+(if f (n+1) then 1 else 0)=
      (if f 0 then 1 else 0)+(tally (fun j=>f (j+1)) n+(if f (n+1) then 1 else 0))
    rw [ih,Nat.add_assoc]

private theorem tally_add (f : Nat→Bool) (k n : Nat) :
    tally f (k+n)=tally f k+tally (fun j=>f (k+j)) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    change tally f (k+n)+(if f (k+n) then 1 else 0)=
      tally f k+(tally (fun j=>f (k+j)) n+(if f (k+n) then 1 else 0))
    rw [ih,Nat.add_assoc]

private theorem reverse (f : Int→Bool) (n : Nat) (L R : Int) (span : R=L+(n:Int)-1) :
    tally (fun j : Nat=>f (L+(j:Int))) n=tally (fun j : Nat=>f (R-(j:Int))) n := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have past:=ih (R-1) (by omega)
    have move : (fun j : Nat=>f ((R-1)-(j:Int)))=(fun j : Nat=>f (R-((j+1:Nat):Int))) := by
      funext j
      rw [show (R-1)-(j:Int)=R-((j+1:Nat):Int) by omega]
    rw [move] at past
    rw [tally_cons (fun j : Nat=>f (R-(j:Int))) n]
    change tally (fun j : Nat=>f (L+(j:Int))) n+(if f (L+(n:Int)) then 1 else 0)=
      (if f (R-(0:Int)) then 1 else 0)+tally (fun j : Nat=>f (R-((j+1:Nat):Int))) n
    rw [past,show L+(n:Int)=R by omega,show R-(0:Int)=R by omega,Nat.add_comm]

theorem weight_eq_population (x : Nat→Int→Bool) (a : Nat) :
    rowWeight x a=population x a := by
  let f:=fun j : Nat=>x a (-(a:Int)+(j:Int))
  have same : (fun j : Nat=>site x (j+2) a)=f := by
    funext j
    unfold site
    rw [show ((j+2:Nat):Int)-2-(a:Int)= -(a:Int)+(j:Int) by omega]
  unfold rowWeight population
  rw [same,show 2*a+1=(a+1)+a by omega,tally_add f (a+1) a]
  have left:=reverse (x a) (a+1) (-(a:Int)) 0 (by omega)
  have l : tally f (a+1)=tally (fun j : Nat=>x a (-(j:Int))) (a+1) := by
    simpa only [f,Int.zero_sub] using left
  have right : (fun j : Nat=>f (a+1+j))=(fun j : Nat=>x a ((j+1:Nat):Int)) := by
    funext j
    dsimp [f]
    rw [show -(a:Int)+((a+1+j:Nat):Int)=((j+1:Nat):Int) by omega]
  rw [l,right]

end Rule30RowCensus
#print axioms Rule30RowCensus.weight_eq_population
