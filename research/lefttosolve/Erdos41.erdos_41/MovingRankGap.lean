module
prelude
public import CubicGapTail

@[expose] public section
namespace Erdos41.MovingRankGap
open CrossingHorizon CrossingScaleGeometry CubicHeightExcess WideDyadicHarmonic
open WideCubicScaleMass WideEmptyStarts WideHarmonicTiling CubicGapCharge CubicGapPartition

private theorem ratio_exp (h : Nat) : ratio h=2^(2*levels h+4) := by
  rw [Nat.pow_add, Nat.pow_mul]
  change 16*4^(levels h)=4^(levels h)*16
  exact Nat.mul_comm _ _

/-- Only the height of the row at the single initial rank is required.
The parameter c measures the number of binary exponents consumed by this height. -/
theorem window (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (K m N R c q : Nat)
    (rp : 0<R) (mpos : 0<m) (before : f m<(R*m)^3)
    (price : 9*(lower (54*K+1) R+1)≤2^c)
    (late : 2*(c+(2*levels (54*K+1)+4))≤q) (endpoint_bound : m*2^q≤N) :
    ∃T,0<T ∧ q*T≤206640*measure (selected m N K f) (fun j => (486*T*gap f j)/(rank j)^3) := by
  let h := 54*K+1
  let a := lower h R
  let M := R*m
  let L := levels h
  let d := 2*L+4
  have hp : 0<h := Nat.succ_pos _
  have lfour : 4≤L := by dsimp [L,levels]; omega
  have dp : 0<d := by dsimp [d]; omega
  change 2*(c+d)≤q at late
  change 9*(a+1)≤2^c at price
  have mp : 0<M := Nat.mul_pos rp mpos
  have Msmall := Nat.le_trans (lower_base (levels h) M)
    (Nat.le_mul_of_pos_left (base (levels h) M) (Nat.mul_pos (by decide : 0<4) hp))
  have low : f m<(lower h M)^3 := Nat.lt_of_lt_of_le before (Nat.pow_le_pow_left Msmall 3)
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
  have cutoff := Nat.mul_le_mul_left z price
  have up : z*2^c≤2^q := by
    rw [pow,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have endRank : 9*(lower h B+1)≤N := by
    have lm : lower h B=z*(m*a) := by change lower h ((R*m)*z)=z*(m*a); rw [lower_mul,lower_mul]
    have size : 9*(z*(m*a)+1)≤m*(z*(9*(a+1))) := by
      have e : m*(z*(9*(a+1)))=9*(z*(m*a))+9*(m*z) := by grind only
      have mz := Nat.mul_pos mpos positive
      rw [e,Nat.mul_add]; omega
    rw [lm]
    exact Nat.le_trans size (Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_trans cutoff up)) endpoint_bound)
  have endpoint := rank_le f inc valid N
  change N+1≤9*(height (f N)+1) at endpoint
  have last : lower h B≤height (f N) := by omega
  have after := Nat.le_trans (Nat.pow_le_pow_left last 3) (floor_spec (f N)).1
  have value := CubicGapTail.interval_mass f inc valid m N K h M b (Nat.le_refl _) mp low after
  let S := measure (selected m N K f) (fun j => (486*T*gap f j)/(rank j)^3)
  change (b*L)*T≤34440*S at value
  have first := Nat.mul_le_mul_right T cost
  have second := Nat.mul_le_mul_left 6 value
  rw [Nat.mul_assoc] at first
  refine ⟨T,tp,?_⟩
  exact Nat.le_trans first (by simpa only [←Nat.mul_assoc] using second)

/-- A uniform threshold for arbitrary moving rank intervals in every sequence
whose height obeys the same cubic bound. -/
theorem uniform (D K : Nat) :
    ∃q₀,∀(f : Nat → Nat), Increasing f → ListTripleBridge.Unique (fun x => ∃i,f i=x) →
      (∀i,f i≤(D*(i+1))^3) → ∀q,q₀≤q → ∀m N,0<m → m*2^q≤N →
      ∃T,0<T ∧ q*T≤206640*measure (selected m N K f) (fun j => (486*T*gap f j)/(rank j)^3) := by
  let R := 2*D+1
  let h := 54*K+1
  let c := 9*(lower h R+1)
  refine ⟨2*(c+(2*levels h+4)),fun f inc valid cap q late m N mpos endpoint => ?_⟩
  have scaleLow : D*(m+1)<R*m := by
    have bound := Nat.mul_le_mul_left D (show m+1≤2*m by omega)
    have expand : R*m=D*(2*m)+m := by dsimp only [R]; grind only
    rw [expand]; omega
  exact window f inc valid K m N R c q (Nat.succ_pos _) mpos
    (Nat.lt_of_le_of_lt (cap m) (Nat.pow_lt_pow_left scaleLow (by decide)))
    (Nat.le_of_lt (Nat.lt_pow_self (n:=c) (a:=2) (by decide))) late endpoint

end Erdos41.MovingRankGap
#print axioms Erdos41.MovingRankGap.window
#print axioms Erdos41.MovingRankGap.uniform
