module
prelude
public import CubicGapPartition

@[expose] public section
namespace Erdos41.CubicGapTail
open CrossingHorizon CrossingScaleGeometry CubicHeightExcess WideDyadicHarmonic
open WideCubicScaleMass WideEmptyStarts WideHarmonicTiling CubicGapCharge CubicGapPartition

/-- Moving geometric cube-scale positivity transfers to the actual
normalized rank-gap tail for every pair of admissible endpoint ranks. -/
theorem interval_mass (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (m n K h M b : Nat)
    (big : 54*K+1≤h) (mp : 0<M) (before : f m<(lower h M)^3)
    (after : (lower h (scale h M b))^3≤f n) :
    let T := upper h (scale h M b)
    (b*levels h)*T≤34440*measure (selected m n K f) (fun j => (486*T*gap f j)/(rank j)^3) := by
  let A := fun x => ∃i,f i=x
  let B := scale h M b
  let T := upper h B
  have hp : 0<h := by omega
  obtain ⟨xs,nd,where_,mass⟩ := moving_blocks A valid hp mp b
  have bounds (k : Nat) (hk : k∈xs) : f m<k^3 ∧ k^3≤f n ∧ empty A h k := by
    obtain ⟨lo,hi,miss⟩ := where_ k hk
    exact ⟨Nat.lt_of_lt_of_le before (Nat.pow_le_pow_left lo 3),
      Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hi) 3) after,miss⟩
  exact Nat.le_trans mass (Nat.mul_le_mul_left 34440 (transfer f inc valid m n K h T big xs nd bounds))

/-- Every thresholded gap tail has arbitrarily large reciprocal rank
mass past every starting rank. The integer denominator T is shared by
all summands and the exponent 3 corresponds to the normalized gap times
the logarithmic rank weight. -/
theorem divergent (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (m K p : Nat) :
    ∃n T,0<T ∧ p*T≤measure (selected m n K f) (fun j => (486*T*gap f j)/(rank j)^3) := by
  let h := 54*K+1
  let M := floorBase f m
  let b := 34440*p
  let B := scale h M b
  let T := upper h B
  let E := lower h B
  let n := 9*(E+1)
  have hp : 0<h := Nat.succ_pos _
  have mp : 0<M := Nat.succ_pos _
  have bp : 0<B := Nat.mul_pos mp (Nat.pow_pos (ratio_pos h))
  have tp : 0<T := Nat.mul_pos (Nat.mul_pos (by decide) hp)
    (Nat.mul_pos (base_pos bp) (Nat.pow_pos (by decide)))
  have Msmall := Nat.le_trans (lower_base (levels h) M)
    (Nat.le_mul_of_pos_left (base (levels h) M) (Nat.mul_pos (by decide : 0<4) hp))
  have low : f m<(lower h M)^3 := Nat.lt_of_lt_of_le (floor_spec (f m)).2 (Nat.pow_le_pow_left Msmall 3)
  have last := rank_le f inc valid n
  change 9*(E+1)+1≤9*(height (f n)+1) at last
  have end_ : E^3≤f n := Nat.le_trans (Nat.pow_le_pow_left (show E≤height (f n) by omega) 3) (floor_spec _).1
  have sum := interval_mass f inc valid m n K h M b (Nat.le_refl _) mp low end_
  let S := measure (selected m n K f) (fun j => (486*T*gap f j)/(rank j)^3)
  change (b*levels h)*T≤34440*S at sum
  have lpos : 0<levels h := by dsimp [levels]; omega
  have many : 34440*(p*T)≤(b*levels h)*T := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right T (Nat.le_mul_of_pos_right b lpos)
  exact ⟨n,T,tp,Nat.le_of_mul_le_mul_left (Nat.le_trans many sum) (by decide)⟩

end Erdos41.CubicGapTail
#print axioms Erdos41.CubicGapTail.interval_mass
#print axioms Erdos41.CubicGapTail.divergent
