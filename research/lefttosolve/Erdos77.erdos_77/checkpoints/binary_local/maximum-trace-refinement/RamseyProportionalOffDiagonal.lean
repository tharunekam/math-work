import RamseyExplicitPins
import RamseyProfileArithmetic

namespace Erdos77Traces

open SimpleGraph

private theorem remove_incidence_cost (N D m d P Q C B : ℕ)
    (mean : m*D≤N*(m-d)) (raw : N*(P+(m-d)*Q)≤C*B+(m*D)*Q) :
    N*P≤C*B := by
  have cost := Nat.mul_le_mul_right Q mean
  rw [Nat.mul_assoc N (m-d) Q] at cost
  rw [Nat.mul_add] at raw
  omega

private theorem cancel_binomial (D N C P b B : ℕ) (positive : 0<C)
    (dn : D≤N) (row : C≤b*P) (raw : N*P≤C*B) : D≤b*B := by
  have left := Nat.mul_le_mul_left D row
  have right := Nat.mul_le_mul_left b ((Nat.mul_le_mul_right P dn).trans raw)
  have e1 : D*(b*P)=b*(D*P) := by ac_rfl
  have e2 : b*(C*B)=(b*B)*C := by ac_rfl
  rw [e1] at left
  rw [e2] at right
  exact Nat.le_of_mul_le_mul_right (left.trans right) positive

/-- At a fourfold step, distances r may grow linearly with k. -/
theorem fourfold_proportional_distance (k r : ℕ) (hk : 256≤k) (positive : 0<r)
    (distance : 224*r≤k) (jump : 4*diagonalRamsey k≤diagonalRamsey (k+1)) :
    diagonalRamsey k-1≤3^r*(classicalRamsey (k-r) (k+1)-1) := by
  let D := diagonalRamsey k-1
  let H := (diagonalRamsey (k+1)-2)/2
  let B := classicalRamsey (k-r) (k+1)-1
  have growth := Erdos77Bounds.le_diagonalRamsey k
  have big : 28*r≤D := by dsimp [D]; omega
  have half : 2*D≤H := by dsimp [D,H]; omega
  have floor : D≤H-7*r := by omega
  have slack : 7*D≤4*(H-7*r) := by omega
  have count : (7*r)*D≤(H-7*r)*(7*r-3*r) := by
    rw [show 7*r-3*r=4*r by omega]
    calc
      _ = (7*D)*r := by ac_rfl
      _ ≤ (4*(H-7*r))*r := Nat.mul_le_mul_right r slack
      _ = _ := by ac_rfl
  have raw := forced_off_diagonal_from_jump k (7*r) (3*r) (r-1) hk (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [show r-1+1=r by omega] at raw
  have upper := remove_incidence_cost (H-7*r) D (7*r) (3*r) ((3*r).choose r)
    ((3*r).choose (r-1)) ((7*r).choose r) B count raw
  have sample : (7*r).choose r≤3^r*(3*r).choose r := by
    simpa only [one_pow,Nat.one_mul] using Erdos77OffProfile.choose_ratio r (3*r) (7*r) 1 3
      (fun i hi => by omega)
  exact cancel_binomial D (H-7*r) _ _ (3^r) B (Nat.choose_pos (by omega)) floor sample upper

/-- A threefold step forces a fourth-power comparison on the same
proportional-distance range up to its explicit pin budget. -/
theorem threefold_proportional_distance (k r : ℕ) (hk : 256≤k) (positive : 0<r)
    (distance : 416*r≤k) (jump : 3*diagonalRamsey k≤diagonalRamsey (k+1)) :
    diagonalRamsey k-1≤4^r*(classicalRamsey (k-r) (k+1)-1) := by
  let D := diagonalRamsey k-1
  let H := (diagonalRamsey (k+1)-2)/2
  let B := classicalRamsey (k-r) (k+1)-1
  have growth := Erdos77Bounds.le_diagonalRamsey k
  have big : 234*r≤D := by dsimp [D]; omega
  have half : 3*D≤2*H := by dsimp [D,H]; omega
  have floor : D≤H-13*r := by omega
  have slack : 13*D≤9*(H-13*r) := by omega
  have count : (13*r)*D≤(H-13*r)*(13*r-4*r) := by
    rw [show 13*r-4*r=9*r by omega]
    calc
      _ = (13*D)*r := by ac_rfl
      _ ≤ (9*(H-13*r))*r := Nat.mul_le_mul_right r slack
      _ = _ := by ac_rfl
  have raw := forced_off_diagonal_from_jump k (13*r) (4*r) (r-1) hk (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [show r-1+1=r by omega] at raw
  have upper := remove_incidence_cost (H-13*r) D (13*r) (4*r) ((4*r).choose r)
    ((4*r).choose (r-1)) ((13*r).choose r) B count raw
  have sample : (13*r).choose r≤4^r*(4*r).choose r := by
    simpa only [one_pow,Nat.one_mul] using Erdos77OffProfile.choose_ratio r (4*r) (13*r) 1 4
      (fun i hi => by omega)
  exact cancel_binomial D (H-13*r) _ _ (4^r) B (Nat.choose_pos (by omega)) floor sample upper

end Erdos77Traces

#print axioms Erdos77Traces.fourfold_proportional_distance
#print axioms Erdos77Traces.threefold_proportional_distance
