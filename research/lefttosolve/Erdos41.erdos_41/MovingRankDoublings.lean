module
prelude
public import Init
public import Init.Grind

@[expose] public section
namespace Erdos41.MovingRankDoublings

def goodCount (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => goodCount v n + if 2*v n≤v (n+1) then 1 else 0

theorem product (v : Nat → Nat) (M t : Nat) (step : ∀j,j<t → v (j+1)≤(2*M)*v j) :
    v t≤2^t*M^(goodCount v t)*v 0 := by
  induction t with
  | zero => simp [goodCount]
  | succ t ih =>
    have prev := ih (fun j hj => step j (by omega))
    by_cases yes : 2*v t≤v (t+1)
    · rw [goodCount,if_pos yes,Nat.pow_succ,Nat.pow_succ M]
      have paid := Nat.le_trans (step t (by omega)) (Nat.mul_le_mul_left (2*M) prev)
      have eq : (2*M)*(2^t*M^(goodCount v t)*v 0)=(2^t*2)*(M^(goodCount v t)*M)*v 0 := by ac_rfl
      rwa [eq] at paid
    · rw [goodCount,if_neg yes,Nat.add_zero,Nat.pow_succ]
      have paid := Nat.le_trans (show v (t+1)≤2*v t by omega) (Nat.mul_le_mul_left 2 prev)
      have eq : 2*(2^t*M^(goodCount v t)*v 0)=(2^t*2)*M^(goodCount v t)*v 0 := by ac_rfl
      rwa [eq] at paid

/-- Cubic growth across a finite string of rank doublings forces many
doublings of the values, uniformly in the initial rank r. -/
theorem cubic (v : Nat → Nat) (r D t : Nat) (rp : 0<r)
    (lo : ∀j,j≤t → (r*2^j)^3≤36*v j) (hi : ∀j,j≤t → v j≤D*(r*2^j)^3) :
    4^t≤(36*D)*(144*D)^(goodCount v t) := by
  have step (j : Nat) (jt : j<t) : v (j+1)≤(2*(144*D))*v j := by
    have upper := hi (j+1) jt
    have expand : D*(r*2^(j+1))^3=(8*D)*(r*2^j)^3 := by rw [Nat.pow_succ]; grind only
    rw [expand] at upper
    have raw := Nat.le_trans upper (Nat.mul_le_mul_left (8*D) (lo j (by omega)))
    have coeff : (8*D)*(36*v j)=(2*(144*D))*v j := by grind only
    rwa [coeff] at raw
  have top := product v (144*D) t step
  have base := hi 0 (Nat.zero_le _)
  simp only [Nat.pow_zero,Nat.mul_one] at base
  let G := (144*D)^goodCount v t
  have cap := Nat.le_trans top (Nat.mul_le_mul_left (2^t*G) base)
  have result := Nat.le_trans (lo t (Nat.le_refl _)) (Nat.mul_le_mul_left 36 cap)
  have square : 2^t*2^t=4^t := by rw [←Nat.mul_pow]
  have left : (r*2^t)^3=(r^3*2^t)*4^t := by
    rw [Nat.mul_pow,←square]; grind only
  have right : 36*(2^t*G*(D*r^3))=(r^3*2^t)*(36*D*G) := by ac_rfl
  rw [left,right] at result
  exact Nat.le_of_mul_le_mul_left result (Nat.mul_pos (Nat.pow_pos rp) (Nat.pow_pos (by decide)))

/-- An entirely integer logarithmic form; u and w may be the ceiling
binary logarithms of 36D and 144D. -/
theorem count (v : Nat → Nat) (r D t u w : Nat) (rp : 0<r) (constant : 36*D≤2^u) (factor : 144*D≤2^w)
    (lo : ∀j,j≤t → (r*2^j)^3≤36*v j) (hi : ∀j,j≤t → v j≤D*(r*2^j)^3) :
    2*t≤u+w*goodCount v t := by
  have bound := Nat.le_trans (cubic v r D t rp lo hi) (Nat.mul_le_mul constant (Nat.pow_le_pow_left factor (goodCount v t)))
  have lhs : 4^t=2^(2*t) := by rw [Nat.pow_mul]
  rw [lhs,←Nat.pow_mul,←Nat.pow_add] at bound
  apply Classical.byContradiction
  intro wrong
  have opp := Nat.pow_lt_pow_right (a:=2) (by decide) (show u+w*goodCount v t<2*t by omega)
  omega

end Erdos41.MovingRankDoublings
#print axioms Erdos41.MovingRankDoublings.product
#print axioms Erdos41.MovingRankDoublings.cubic
#print axioms Erdos41.MovingRankDoublings.count
