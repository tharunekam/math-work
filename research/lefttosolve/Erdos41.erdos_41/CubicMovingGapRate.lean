module
prelude
public import UniformMovingRankTail

@[expose] public section
namespace Erdos41.CubicMovingGapRate
open CrossingHorizon CubicHeightExcess CubicGapPartition CubicGapMoment MovingRankTransfer
open WideDyadicHarmonic UniformMovingRankTail

/-- The cube root of the dyadic logarithmic width sets a growing normalized-gap threshold. -/
def cutoff (q : Nat) := height q/131072

theorem threshold_cube (K : Nat) : threshold K≤(65536*(K+1))^3 := by
  have cube := Nat.pow_le_pow_left (show 216*K+1≤256*(K+1) by omega) 3
  rw [Nat.mul_pow] at cube
  have constant : 12192768*256^3+640≤65536^3 := by decide
  have absorb := Nat.le_mul_of_pos_right 640 ((show 0<(K+1)^3 from Nat.pow_pos (Nat.succ_pos K)))
  calc
    threshold K=12192768*(216*K+1)^3+640 := threshold_polynomial K
    _≤12192768*(256^3*(K+1)^3)+640 := Nat.add_le_add_right (Nat.mul_le_mul_left _ cube) _
    _≤(12192768*256^3+640)*(K+1)^3 := by
      rw [Nat.add_mul,←Nat.mul_assoc]; exact Nat.add_le_add_left absorb _
    _≤65536^3*(K+1)^3 := Nat.mul_le_mul_right _ constant
    _=(65536*(K+1))^3 := (Nat.mul_pow _ _ _).symm

theorem cutoff_spec (q : Nat) (late : 131072^3≤q) :
    threshold (cutoff q)≤q ∧ height q≤262144*cutoff q := by
  let R := height q
  let k := cutoff q
  have spec := floor_spec q
  change R^3≤q ∧ q<(R+1)^3 at spec
  have big : 131072≤R := by
    apply Classical.byContradiction
    intro wrong
    have hi := Nat.pow_le_pow_left (show R+1≤131072 by omega) 3
    omega
  have step := Nat.mod_add_div R 131072
  change R%131072+131072*k=R at step
  have rest := Nat.mod_lt R (by decide : 0<131072)
  have fit : 65536*(k+1)≤R := by omega
  have cost := Nat.le_trans (threshold_cube k) (Nat.pow_le_pow_left fit 3)
  exact ⟨Nat.le_trans cost spec.1,by change R≤262144*k; omega⟩

/-- The tail above floor(cuberoot(q))/131072 already carries linear mass. -/
theorem first (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (q m N : Nat) (late : 131072^3≤q) (mp : 0<m) (edge : m*2^q≤N) :
    ∃T,0<T ∧ q*T≤6612480*measure (selected m N (cutoff q) f) (weight f T) :=
  at_width (cutoff q) f inc valid q (cutoff_spec q late).1 m N mp edge

/-- The normalized-gap square sum grows at least as q times floor(cuberoot(q)),
uniformly in the original rank, the sequence, and every larger endpoint. -/
theorem square (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (q m N : Nat) (late : 131072^3≤q) (mp : 0<m) (edge : m*2^q≤N) :
    ∃T,0<T ∧ height q*q*T≤(262144*6612480)*measure (selected m N (cutoff q) f) (squareWeight f T) := by
  obtain ⟨cost,rate⟩ := cutoff_spec q late
  obtain ⟨T,tp,paid⟩ := quadratic_at_width (cutoff q) f inc valid q cost m N mp edge
  have raw := Nat.mul_le_mul_right T (Nat.mul_le_mul_right q rate)
  have res := Nat.mul_le_mul_left 262144 paid
  have lhs : (262144*cutoff q)*q*T=262144*(cutoff q*q*T) := by ac_rfl
  rw [lhs] at raw
  rw [←Nat.mul_assoc 262144 6612480] at res
  exact ⟨T,tp,Nat.le_trans raw res⟩

end Erdos41.CubicMovingGapRate
#print axioms Erdos41.CubicMovingGapRate.threshold_cube
#print axioms Erdos41.CubicMovingGapRate.first
#print axioms Erdos41.CubicMovingGapRate.square
