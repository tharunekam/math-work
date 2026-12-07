prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77LevelGrid

/-- A single exact block comparison and its increasing linear reserve. -/
theorem geometric (P Q N t : Nat) (start : N≤t) (growth : Q≤P)
    (first : 2*(N+1)*Q^N≤P^N) (step : Q*(N+2)≤P*(N+1)) :
    2*(t+1)*Q^t≤P^t := by
  suffices h : ∀ i, 2*(N+i+1)*Q^(N+i)≤P^(N+i) by
    have a := h (t-N)
    rwa [show N+(t-N)=t by omega] at a
  intro i
  induction i with
  | zero => exact first
  | succ i ih =>
    let j := N+i
    have slope : Q*(j+2)≤P*(j+1) := by
      rw [show j+2=N+2+i by dsimp [j]; omega,show j+1=N+1+i by dsimp [j]; omega,
        Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add step (Nat.mul_le_mul_right i growth)
    change 2*(j+1+1)*Q^(j+1)≤P^(j+1)
    rw [Nat.pow_succ Q,Nat.pow_succ P]
    calc
      _ = (2*(Q*(j+2)))*Q^j := by ac_rfl
      _ ≤ (2*(P*(j+1)))*Q^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ slope)
      _ = (2*(j+1)*Q^j)*P := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right P ih

/-- Interpolate the certified entire blocks through all residues. -/
theorem level_scale (s u v k N : Nat) (spos : 2≤s) (start : N≤k/s)
    (growth : (v*s^2)^s ≤ u^s*(s-1)^(2*(s-1)))
    (first : 2*(N+1)*((v*s^2)^s)^N ≤ (u^s*(s-1)^(2*(s-1)))^N)
    (step : (v*s^2)^s*(N+2) ≤ (u^s*(s-1)^(2*(s-1)))*(N+1))
    (residue : v*s^2 ≤ u*(s-1)^2) :
    2*(k/s+1)*(v*s^2)^k ≤ u^k*(s-1)^(2*(k-k/s)) := by
  let t := k/s
  let r := k%s
  let b := s-1
  let A := v*s^2
  have split : s*t+r=k := Nat.div_add_mod k s
  have old : s*t=b*t+t := by rw [←Nat.succ_mul,show b.succ=s by dsimp [b]; omega]
  have remain : b*t+r=k-t := by omega
  have blocks := geometric _ _ N t start growth first step
  have tail := Nat.pow_le_pow_left residue r
  have atotal : A^k=(A^s)^t*A^r := by rw [←split,Nat.pow_add,Nat.pow_mul]
  have supp : (b^(2*b))^t*(b^2)^r=b^(2*(k-t)) := by
    rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←remain,Nat.mul_add]
    rw [Nat.mul_assoc]
  have units : (u^s)^t*u^r=u^k := by rw [←Nat.pow_mul,←Nat.pow_add,split]
  change 2*(t+1)*A^k≤u^k*b^(2*(k-t))
  calc
    _ = (2*(t+1)*(A^s)^t)*A^r := by rw [atotal]; ac_rfl
    _ ≤ (u^s*b^(2*b))^t*(u*b^2)^r := Nat.mul_le_mul blocks tail
    _ = ((u^s)^t*u^r)*((b^(2*b))^t*(b^2)^r) := by rw [Nat.mul_pow,Nat.mul_pow]; ac_rfl
    _ = _ := by rw [supp,units]

/-- Convert an exact growth-level certificate into the degree budget
for a largest-clique trace at denominator s. -/
theorem level_charge (s u v k N L D : Nat) (spos : 2≤s) (vpos : 0<v)
    (start : N≤k/s) (growth : (v*s^2)^s ≤ u^s*(s-1)^(2*(s-1)))
    (first : 2*(N+1)*((v*s^2)^s)^N ≤ (u^s*(s-1)^(2*(s-1)))^N)
    (step : (v*s^2)^s*(N+2) ≤ (u^s*(s-1)^(2*(s-1)))*(N+1))
    (residue : v*s^2≤u*(s-1)^2) (level : u^k≤v^k*D)
    (poly : 2*(k+1)*k≤D)
    (width : L*(s-1)^(2*(k-k/s))≤s^(2*k)) :
    (k/s+1)*(L+k)≤D := by
  let t := k/s
  let e := 2*(k-t)
  let b := s-1
  have pos : 0<b := by dsimp [b]; omega
  have scale := level_scale s u v k N spos start growth first step residue
  have bound : (2*((t+1)*L))*(v^k*b^e)≤D*(v^k*b^e) := by
    calc
      _ = (2*(t+1)*v^k)*(L*b^e) := by ac_rfl
      _ ≤ (2*(t+1)*v^k)*s^(2*k) := Nat.mul_le_mul_left _ width
      _ = 2*(t+1)*(v*s^2)^k := by rw [Nat.mul_pow v (s^2) k,Nat.pow_mul s 2 k]; ac_rfl
      _ ≤ u^k*b^e := scale
      _ ≤ (v^k*D)*b^e := Nat.mul_le_mul_right _ level
      _ = _ := by ac_rfl
  have lhs := Nat.le_of_mul_le_mul_right bound (Nat.mul_pos (Nat.pow_pos vpos) (Nat.pow_pos pos))
  have small : t+1≤k+1 := Nat.add_le_add_right (Nat.div_le_self ..) _
  have rhs := Nat.le_trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 small)) poly
  rw [Nat.mul_assoc] at rhs
  change (t+1)*(L+k)≤D
  rw [Nat.mul_add]
  omega

/-- Finite integer checks used by every row of the growth profile. -/
structure Certificate (s u v N : Nat) : Prop where
  width : 2≤s
  denominator : 0<v
  growth : (v*s^2)^s ≤ u^s*(s-1)^(2*(s-1))
  first : 2*(N+1)*((v*s^2)^s)^N ≤ (u^s*(s-1)^(2*(s-1)))^N
  step : (v*s^2)^s*(N+2) ≤ (u^s*(s-1)^(2*(s-1)))*(N+1)
  tail : v*s^2≤u*(s-1)^2

end Erdos77LevelGrid

#print axioms Erdos77LevelGrid.geometric
#print axioms Erdos77LevelGrid.level_scale
#print axioms Erdos77LevelGrid.level_charge
