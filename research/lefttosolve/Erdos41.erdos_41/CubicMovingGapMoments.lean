module
prelude
public import CubicMovingGapRate

@[expose] public section
namespace Erdos41.CubicMovingGapMoments
open CrossingHorizon CubicHeightExcess CubicGapCharge CubicGapPartition MovingRankTransfer
open WideDyadicHarmonic CubicMovingGapRate

def moment (f : Nat → Nat) (s T j : Nat) :=
  (486*T*(gap f j)^(s+1))/(rank j)^(2*s+3)

theorem dominate (f : Nat → Nat) (K s T j : Nat) (big : K*(rank j)^2≤gap f j) :
    K^s*weight f T j≤moment f s T j := by
  let R := rank j
  let G := gap f j
  let W := weight f T j
  have bound : W*R^3≤486*T*G := Nat.div_mul_le_self _ _
  have power := Nat.pow_le_pow_left big s
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos j))).2
  calc
    (K^s*W)*R^(2*s+3)=(W*R^3)*(K*R^2)^s := by
      simp only [Nat.pow_add,Nat.pow_mul,Nat.mul_pow]; ac_rfl
    _≤(486*T*G)*G^s := Nat.mul_le_mul bound power
    _=486*T*G^(s+1) := by rw [Nat.pow_succ]; ac_rfl

/-- For every integer order s+1≥1, the normalized-gap moment on the
growing tail has lower bound proportional to q·floor(cuberoot(q))^s. -/
theorem lower (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (s q m N : Nat) (late : 131072^3≤q) (mp : 0<m) (edge : m*2^q≤N) :
    ∃T,0<T ∧ (height q)^s*q*T≤(262144^s*6612480)*measure (selected m N (cutoff q) f) (moment f s T) := by
  let K := cutoff q
  let xs := selected m N K f
  obtain ⟨T,tp,first_⟩ := first f inc valid q m N late mp edge
  have dom := CubicGapMoment.measure_mul_le xs (weight f T) (moment f s T) (K^s)
    (fun j hj => dominate f K s T j (Nat.le_of_lt (selected_mem.mp hj).2.2))
  have mass := Nat.mul_le_mul_left (K^s) first_
  have reorder : K^s*(6612480*measure xs (weight f T))=6612480*(K^s*measure xs (weight f T)) := by ac_rfl
  rw [reorder] at mass
  have result := Nat.le_trans mass (Nat.mul_le_mul_left 6612480 dom)
  have bound := Nat.pow_le_pow_left (cutoff_spec q late).2 s
  rw [Nat.mul_pow] at bound
  have start := Nat.mul_le_mul_right T (Nat.mul_le_mul_right q bound)
  have scale : (262144^s*(cutoff q)^s)*q*T=262144^s*(K^s*(q*T)) := by dsimp only [K]; ac_rfl
  rw [scale] at start
  have huge := Nat.mul_le_mul_left (262144^s) result
  rw [←Nat.mul_assoc (262144^s) 6612480] at huge
  exact ⟨T,tp,Nat.le_trans start huge⟩

end Erdos41.CubicMovingGapMoments
#print axioms Erdos41.CubicMovingGapMoments.dominate
#print axioms Erdos41.CubicMovingGapMoments.lower
