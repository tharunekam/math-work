import RamseyExplicitPins

namespace Erdos77Traces

open SimpleGraph

/-- A rational half-degree level p/q forces the entire fixed-distance
off-diagonal profile using pt pins, with an explicit additive pin cost.
The multiplicative coefficient is the finite binomial sampling ratio. -/
theorem rational_jump_profile (k p q t s : ℕ) (hk : 256≤k) (pq : q≤p)
    (qpos : 0<q) (tpos : 0<t) (pins : p*t≤k/32+1) (sr : s+1≤k)
    (jump : p*(diagonalRamsey k-1)≤q*((diagonalRamsey (k+1)-2)/2)) :
    p*(diagonalRamsey k-1)*((p-q)*t).choose (s+1) ≤
      q*(p*t).choose (s+1)*(classicalRamsey (k-(s+1)) (k+1)-1) +
      (q*(p*t))*(((p-q)*t).choose (s+1)+(q*t)*((p-q)*t).choose s) := by
  let D := diagonalRamsey k-1
  let H := (diagonalRamsey (k+1)-2)/2
  let m := p*t
  let d := (p-q)*t
  let P := d.choose (s+1)
  let Q := d.choose s
  let A := P+(q*t)*Q
  let B := classicalRamsey (k-(s+1)) (k+1)-1
  change p*D≤q*H at jump
  have fit : D≤H := by
    have scaled := (Nat.mul_le_mul_right D pq).trans jump
    rw [Nat.mul_comm q D,Nat.mul_comm q H] at scaled
    exact Nat.le_of_mul_le_mul_right scaled qpos
  have enough := (explicit_pin_budget k m hk (Nat.mul_pos (by omega) tpos) pins).trans fit
  have dm : d≤m := Nat.mul_le_mul_right t (Nat.sub_le p q)
  have parts : d+q*t=m := by
    dsimp [d,m]
    rw [← Nat.add_mul,Nat.sub_add_cancel pq]
  have raw := actual_jump_forces_off_diagonal k m d s (by omega) dm sr enough
  change (H-m)*(P+(m-d)*Q)≤m.choose (s+1)*B+(m*D)*Q at raw
  rw [show m-d=q*t by omega] at raw
  change (H-m)*A≤m.choose (s+1)*B+(m*D)*Q at raw
  have hpad : p*D≤q*((H-m)+m) := jump.trans (Nat.mul_le_mul_left q (by omega))
  have scaled := (Nat.mul_le_mul_right A hpad)
  have mult := Nat.mul_le_mul_left q raw
  have rearr : p*D*A=p*D*P+q*((m*D)*Q) := by
    dsimp [A,m]
    rw [Nat.mul_add]
    ac_rfl
  have hp : (q*((H-m)+m))*A=(q*(H-m))*A+(q*m)*A := by
    rw [Nat.mul_add q (H-m) m,Nat.add_mul]
  rw [rearr,hp] at scaled
  rw [Nat.mul_add q (m.choose (s+1)*B) ((m*D)*Q)] at mult
  have left : (q*(H-m))*A=q*((H-m)*A) := Nat.mul_assoc ..
  rw [left] at scaled
  change p*D*P≤q*m.choose (s+1)*B+(q*m)*A
  rw [Nat.mul_assoc]
  omega

end Erdos77Traces

#print axioms Erdos77Traces.rational_jump_profile
