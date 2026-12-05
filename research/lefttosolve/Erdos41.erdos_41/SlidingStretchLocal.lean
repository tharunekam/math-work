module
prelude
public import SlidingStretchSize
public import StretchSums

@[expose] public section
namespace Erdos41.SlidingStretchLocal
open WideDyadicHarmonic StretchPartition SlidingStretchSize
open CubicDeletionBox (pick)

def test (f : Nat → Nat) (K m j : Nat) := decide (K*m^2<f (j+1)-f j)
def rows (f : Nat → Nat) (K m b : Nat) := runs (test f K m) b m
def count (f : Nat → Nat) (K m b : Nat) := badCount (test f K m) b m
noncomputable def useful (f : Nat → Nat) (K P m b : Nat) := pick (fun x : Run => long P m x.2) (rows f K m b)

private theorem remainder {d P m r : Nat} (dp : 0<d) (pp : 0<P) (large : 4096*d*P≤m)
    (offsets : 256*P*r≤m) (x : Run) :
    4*P*x.2≤256*P*StretchSums.indicator (fun z : Run => long P m z.2) (fun z => extent z.2) x+m := by
  classical
  by_cases yes : long P m x.2
  · have small := (stretch_bounds dp pp large offsets yes).2.2.2.2
    have multiply := Nat.mul_le_mul_left (4*P) small
    rw [StretchSums.indicator,if_pos yes]
    have clean : 4*P*(64*extent x.2)=256*P*extent x.2 := by grind only
    rw [clean] at multiply
    exact Nat.le_trans multiply (Nat.le_add_right _ _)
  · rw [StretchSums.indicator,if_neg yes,Nat.mul_zero,Nat.zero_add]
    dsimp only [long] at yes
    omega

private theorem constant {α : Type} (xs : List α) (m : Nat) : measure xs (fun _ => m)=m*xs.length := by
  induction xs with
  | nil => simp [WideDyadicHarmonic.measure]
  | cons x xs ih =>
    change m+measure xs (fun _ => m)=m*(xs.length+1)
    rw [ih,Nat.mul_succ,Nat.add_comm]

/-- A single favorable window, no matter where it is situated, issues a
fixed proportion of X/(dP) tickets in the uniform anchor band. -/
theorem pay (f : Nat → Nat) {d P K m b r X : Nat} (dp : 0<d) (pp : 0<P)
    (large : 4096*d*P≤m) (offsets : 256*P*r≤m) (vol : m*m*r=X)
    (favorable : count f K m b<P) :
    X≤524288*d*P*measure (useful f K P m b) (fun x => anchor d P m*extent x.2*r) := by
  let rs := rows f K m b
  let B := count f K m b
  let ys := useful f K P m b
  let T := measure ys (fun z => extent z.2)
  let e := anchor d P m
  have acc := accounting (test f K m) m b
  change rs.length=B+1 ∧ B+measure rs Prod.snd=m at acc
  have sum := StretchSums.mono rs (fun x => 4*P*x.2)
    (fun x => 256*P*StretchSums.indicator (fun z : Run => long P m z.2) (fun z => extent z.2) x+m)
    (fun x _ => remainder dp pp large offsets x)
  rw [measure_mul,StretchSums.add,measure_mul,StretchSums.filtered,constant] at sum
  change 4*P*measure rs Prod.snd≤256*P*T+m*rs.length at sum
  have cnt : rs.length≤P := by change B<P at favorable; omega
  have cost := Nat.le_trans sum (Nat.add_le_add_left (Nat.mul_le_mul_left m cnt) _)
  have left : 4*P*measure rs Prod.snd=P*(4*measure rs Prod.snd) := by ac_rfl
  have right : 256*P*T+m*P=P*(256*T+m) := by grind only
  rw [left,right] at cost
  have cleared := Nat.le_of_mul_le_mul_left cost pp
  have capB : 4*B≤m := by
    have dcap := Nat.mul_le_mul_right P (show 4≤4096*d by omega)
    change B<P at favorable
    omega
  have middle : m≤128*T := by omega
  have ecap := (anchor_bounds dp pp large).2.2
  change m≤4096*d*P*e at ecap
  have both := Nat.mul_le_mul_right r (Nat.mul_le_mul ecap middle)
  rw [vol] at both
  have factor : (4096*d*P*e)*(128*T)*r=524288*d*P*((e*r)*T) := by grind only
  rw [factor] at both
  have total : measure ys (fun x => e*extent x.2*r)=(e*r)*T := by
    have swap := measure_congr ys (fun x => e*extent x.2*r) (fun x => (e*r)*extent x.2) (fun _ _ => by ac_rfl)
    rw [swap,measure_mul]
  rwa [total]

end Erdos41.SlidingStretchLocal
#print axioms Erdos41.SlidingStretchLocal.pay
