module
prelude
public import CubicGapTail

@[expose] public section
namespace Erdos41.CubicGapDyadic
open CrossingHorizon CrossingScaleGeometry CubicHeightExcess WideDyadicHarmonic
open WideCubicScaleMass WideEmptyStarts WideHarmonicTiling CubicGapCharge CubicGapPartition

private theorem ratio_exp (h : Nat) : ratio h=2^(2*levels h+4) := by
  rw [Nat.pow_add, Nat.pow_mul]
  change 16*4^(levels h)=4^(levels h)*16
  exact Nat.mul_comm _ _

/-- At every sufficiently late dyadic rank 2^q, the large-gap tail past a
fixed initial rank contributes at least an absolute constant times q in
integer reciprocal units. The slope works for every threshold K. -/
theorem all_late (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (m K : Nat) :
    ∃q₀,∀q,q₀≤q → ∃T,0<T ∧ q*T≤206640*
      measure (selected m (2^q) K f) (fun j => (486*T*gap f j)/(rank j)^3) := by
  let h := 54*K+1
  let M := floorBase f m
  let L := levels h
  let d := 2*L+4
  let a := lower h M
  let c := 9*(a+1)
  have hp : 0<h := Nat.succ_pos _
  have mp : 0<M := Nat.succ_pos _
  have lfour : 4≤L := by dsimp [L,levels]; omega
  have dp : 0<d := by dsimp [d]; omega
  have Msmall := Nat.le_trans (lower_base (levels h) M)
    (Nat.le_mul_of_pos_left (base (levels h) M) (Nat.mul_pos (by decide : 0<4) hp))
  have low : f m<a^3 := Nat.lt_of_lt_of_le (floor_spec (f m)).2 (Nat.pow_le_pow_left Msmall 3)
  refine ⟨2*(c+d),fun q late => ?_⟩
  let b := (q-c)/d
  let B := scale h M b
  let T := upper h B
  let z := (ratio h)^b
  have positive : 0<z := Nat.pow_pos (ratio_pos h)
  have bp : 0<B := Nat.mul_pos mp positive
  have tp : 0<T := Nat.mul_pos (Nat.mul_pos (by decide) hp)
    (Nat.mul_pos (base_pos bp) (Nat.pow_pos (by decide)))
  have rem := Nat.mod_add_div (q-c) d
  change (q-c)%d+d*b=q-c at rem
  have remLt := Nat.mod_lt (q-c) dp
  have budget : c+d*b≤q := by omega
  have cost : q≤6*(b*L) := by
    have dsmall : d≤3*L := by dsimp [d]; omega
    have db := Nat.mul_le_mul_right b dsmall
    have order : (3*L)*b=3*(b*L) := by ac_rfl
    rw [order] at db
    omega
  have pow : z=2^(d*b) := by
    change (ratio h)^b=2^(d*b)
    rw [ratio_exp,←Nat.pow_mul]
  have cutoff := Nat.mul_le_mul_left z (Nat.le_of_lt (Nat.lt_pow_self (n:=c) (a:=2) (by decide)))
  change z*c≤z*2^c at cutoff
  have up : z*2^c≤2^q := by
    rw [pow,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 1≤z := positive
  have endRank : 9*(lower h B+1)≤2^q := by
    have le : 9*(z*a+1)≤z*c := by
      have e : z*c=9*(z*a)+9*z := by dsimp only [c]; grind only
      rw [e,Nat.mul_add]; omega
    change 9*(lower h (M*z)+1)≤2^q
    rw [lower_mul]
    exact Nat.le_trans le (Nat.le_trans cutoff up)
  have endpoint := rank_le f inc valid (2^q)
  change 2^q+1≤9*(height (f (2^q))+1) at endpoint
  have last : lower h B≤height (f (2^q)) := by omega
  have after := Nat.le_trans (Nat.pow_le_pow_left last 3) (floor_spec (f (2^q))).1
  have value := CubicGapTail.interval_mass f inc valid m (2^q) K h M b (Nat.le_refl _) mp low after
  let S := measure (selected m (2^q) K f) (fun j => (486*T*gap f j)/(rank j)^3)
  change (b*L)*T≤34440*S at value
  have first := Nat.mul_le_mul_right T cost
  have second := Nat.mul_le_mul_left 6 value
  rw [Nat.mul_assoc] at first
  refine ⟨T,tp,?_⟩
  exact Nat.le_trans first (by simpa only [←Nat.mul_assoc] using second)

end Erdos41.CubicGapDyadic
#print axioms Erdos41.CubicGapDyadic.all_late
