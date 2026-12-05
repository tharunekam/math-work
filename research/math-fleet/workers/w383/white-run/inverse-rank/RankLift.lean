import InverseRank

namespace Rule30InverseRank

def bit (b : Bool) : Nat := if b then 1 else 0
def encode (a b c d : Bool) : State := fromNat (bit a+2*bit b+4*bit c+8*bit d)

theorem actual_step : ∀a b c d e : Bool,
    step (forward a b c d e) (encode b c d e)=encode a b c d := by decide

def boundary (x : Int→Bool) (j : Int) := encode (x j) (x (j+1)) (x (j+2)) (x (j+3))
def scan (y : Int→Bool) : Nat→Int→List Bool
  | 0,_ => []
  | n+1,j => y (j+1)::scan y n (j-1)

theorem read_row (x y : Int→Bool)
    (law : ∀j, y (j+2)=forward (x j) (x (j+1)) (x (j+2)) (x (j+3)) (x (j+4)))
    (m : Nat) (j : Int) : run (scan y m j) (boundary x j)=boundary x (j-(m:Int)) := by
  induction m generalizing j with
  | zero => simp [scan,run]
  | succ m ih =>
    have atj:=law (j-1)
    rw [show j-1+2=j+1 by omega,show j-1+1=j by omega,
      show j-1+3=j+2 by omega,show j-1+4=j+3 by omega] at atj
    have inverse_at : step (y (j+1)) (boundary x j)=boundary x (j-1) := by
      rw [atj]
      have e:=actual_step (x (j-1)) (x j) (x (j+1)) (x (j+2)) (x (j+3))
      simpa only [boundary,show j-1+1=j by omega,show j-1+2=j+1 by omega,
        show j-1+3=j+2 by omega] using e
    change run (scan y m (j-1)) (step (y (j+1)) (boundary x j))=_
    rw [inverse_at,ih,show j-1-(m:Int)=j-((m+1:Nat):Int) by omega]

private theorem append_run (x y : List Bool) (s : State) : run (x++y) s=run y (run x s) := by
  induction x generalizing s with
  | nil => rfl
  | cons b x ih => exact ih (step b s)

private theorem append_ones (x y : List Bool) : ones (x++y)=ones x+ones y := by
  induction x with
  | nil => simp [ones]
  | cons b x ih =>
    change cost b+ones (x++y)=cost b+ones x+ones y
    rw [ih,Nat.add_assoc]

private def copies (xs : List Bool) : Nat→List Bool
  | 0 => []
  | n+1 => xs++copies xs n

private theorem copy_ones (xs : List Bool) (n : Nat) : ones (copies xs n)=n*ones xs := by
  induction n with
  | zero => simp [copies,ones]
  | succ n ih => rw [copies,append_ones,ih,Nat.succ_mul,Nat.add_comm]

/-- No nonwhite return word has a length-four cycle on two-step boundary states. -/
theorem no_four_cycle (xs : List Bool) (on : 0<ones xs) (a b c d : State)
    (ab : run xs a=b) (bc : run xs b=c) (cd : run xs c=d) (da : run xs d=a)
    (neab : a≠b) (neac : a≠c) (nead : a≠d) (nebc : b≠c) (nebd : b≠d) (necd : c≠d) : False := by
  have count : 7≤ones (copies xs 8) := by rw [copy_ones]; omega
  obtain ⟨u,v,w,covered⟩:=seven_black (copies xs 8) count
  have A:=covered a
  have B:=covered b
  have C:=covered c
  have D:=covered d
  simp only [copies,append_run,ab,bc,cd,da,run] at A B C D
  rcases A with A|A|A <;> rcases B with B|B|B <;> rcases C with C|C|C <;>
    rcases D with D|D|D <;> first
    | exact neab (A.trans B.symm)
    | exact neac (A.trans C.symm)
    | exact nead (A.trans D.symm)
    | exact nebc (B.trans C.symm)
    | exact nebd (B.trans D.symm)
    | exact necd (C.trans D.symm)

end Rule30InverseRank
#print axioms Rule30InverseRank.actual_step
#print axioms Rule30InverseRank.read_row
#print axioms Rule30InverseRank.no_four_cycle
