module
prelude
public import CrossingHorizon
public import StretchSums

@[expose] public section
namespace Erdos41.MovingSignedGrid
open CrossingHorizon WideDyadicHarmonic

def unit (b t : Nat) := b*2^(8*t)
def scale (b t j : Nat) := (4*unit b t)*2^j
def width (b t : Nat) := (unit b t)^3

theorem positive {b : Nat} (bp : 0<b) (t j : Nat) : 0<scale b t j :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos bp (Nat.pow_pos (by decide)))) (Nat.pow_pos (by decide))

theorem separated (b t i j : Nat) (lt : i<j) : 2*scale b t i≤scale b t j := by
  have pow := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
  rw [Nat.pow_succ] at pow
  have le := Nat.mul_le_mul_left (4*unit b t) pow
  have eq : (4*unit b t)*(2^i*2)=2*scale b t i := by dsimp only [scale]; ac_rfl
  rwa [eq] at le

theorem base_le (b t j : Nat) : b≤scale b t j := by
  have bu : b≤unit b t := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have large := Nat.le_mul_of_pos_right (4*unit b t) ((show 0<2^j from Nat.pow_pos (by decide)))
  change 4*unit b t≤scale b t j at large
  omega

private theorem geometric (n : Nat) : measure (List.range n) (fun j => 4^j)≤4^n := by
  induction n with
  | zero => simp [WideDyadicHarmonic.measure]
  | succ n ih =>
    rw [List.range_succ,StretchSums.append]
    change measure (List.range n) (fun j => 4^j)+(4^n+0)≤4^(n+1)
    rw [Nat.pow_succ]; omega

theorem area {b t : Nat} (bp : 0<b) (tp : 0<t) :
    measure (List.range (2*t)) (fun j => scale b t j*scale b t j)≤width b t := by
  let u := unit b t
  have one (j : Nat) : scale b t j*scale b t j=(16*(u*u))*4^j := by
    have pair : 2^j*2^j=4^j := by rw [←Nat.mul_pow]
    rw [←pair]; dsimp only [scale,u]; grind only
  have same := measure_congr (List.range (2*t)) _ _ (fun j _ => one j)
  rw [same,measure_mul]
  have cost := Nat.mul_le_mul_left (16*(u*u)) (geometric (2*t))
  have exp : 4^(2*t)=2^(4*t) := by
    rw [Nat.pow_mul 4 2 t,Nat.pow_mul 2 4 t]
  rw [exp] at cost
  have four : 16≤2^(4*t) := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤4*t by omega)
  have squared := Nat.mul_le_mul_right (2^(4*t)) four
  rw [←Nat.pow_add,show 4*t+4*t=8*t by omega] at squared
  have use_ := Nat.le_trans squared (Nat.le_mul_of_pos_left (2^(8*t)) bp)
  change 16*2^(4*t)≤u at use_
  have more := Nat.mul_le_mul_left (u*u) use_
  have eq : (16*(u*u))*2^(4*t)=(u*u)*(16*2^(4*t)) := by ac_rfl
  rw [eq] at cost
  exact Nat.le_trans cost (by simpa only [width,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using more)

theorem above_window (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) {b : Nat} (bp : 0<b) (t j : Nat) :
    width b t≤f (2*scale b t j) := by
  let u := unit b t
  have up : 0<u := Nat.mul_pos bp (Nat.pow_pos (by decide))
  have raw := CrossingHorizon.lower f inc valid (2*u)
  have many := Nat.le_mul_of_pos_right (4*u) ((show 0<2^j from Nat.pow_pos (by decide)))
  change 4*u≤scale b t j at many
  have hit := mono inc (i:=3*(2*u)) (j:=2*scale b t j) (by omega)
  have change_ : 2*u*(2*u)*(2*u)=8*u^3 := by grind only
  rw [change_] at raw
  change u^3≤f (2*scale b t j)
  omega

theorem cubic_rank (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) {m : Nat} (mp : 0<m) :
    (4*m)^3≤36*(8*f (4*m)) := by
  have raw := CrossingHorizon.lower f inc valid m
  have order := mono inc (i:=3*m) (j:=4*m) (by omega)
  have positive := inc 0 (4*m) (by omega)
  have eq : (4*m)^3=64*(m*m*m) := by grind only
  rw [eq]; omega

end Erdos41.MovingSignedGrid
#print axioms Erdos41.MovingSignedGrid.area
#print axioms Erdos41.MovingSignedGrid.above_window
#print axioms Erdos41.MovingSignedGrid.cubic_rank
