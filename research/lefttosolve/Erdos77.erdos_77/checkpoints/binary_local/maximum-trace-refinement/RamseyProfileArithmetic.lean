import Mathlib.Data.Nat.Choose.Basic

namespace Erdos77OffProfile

/-- Product comparison for two binomial coefficients using only the
ratios of consecutive factors. No division by a binomial is required. -/
theorem choose_ratio (r x y a b : ℕ)
    (step : ∀ i<r,a*(y-i)≤b*(x-i)) :
    a^r*y.choose r≤b^r*x.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (fun i hi => step i (by omega))
    have both := Nat.mul_le_mul prev (step r (by omega))
    suffices scaled : (a^(r+1)*y.choose (r+1))*(r+1)≤(b^(r+1)*x.choose (r+1))*(r+1) from
      Nat.le_of_mul_le_mul_right scaled (by omega)
    calc
      _ = a^(r+1)*(y.choose (r+1)*(r+1)) := Nat.mul_assoc ..
      _ = (a^r*y.choose r)*(a*(y-r)) := by
        rw [Nat.choose_succ_right_eq,Nat.pow_succ]
        ac_rfl
      _ ≤ (b^r*x.choose r)*(b*(x-r)) := both
      _ = b^(r+1)*(x.choose (r+1)*(r+1)) := by
        rw [Nat.choose_succ_right_eq,Nat.pow_succ]
        ac_rfl
      _ = _ := (Nat.mul_assoc ..).symm

/-- Any rational density a/b below (p-q)/p is realized by x=(p-q)t
out of y=pt pins once t is at least (b+1)r. -/
theorem fixed_fraction (p q a b t r : ℕ) (pq : q<p)
    (gap : a*p<b*(p-q)) (enough : (b+1)*r≤t) :
    a^r*(p*t).choose r≤b^r*((p-q)*t).choose r := by
  apply choose_ratio
  intro i hi
  have rt : r≤t := by
    rw [Nat.add_mul,Nat.one_mul] at enough
    omega
  have tsmall : t≤(p-q)*t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (show 1≤p-q by omega)
  have fit : i≤(p-q)*t := by omega
  have first := Nat.mul_le_mul_right t (show a*p+1≤b*(p-q) by omega)
  have tiny := Nat.mul_le_mul_left b (show i≤r by omega)
  have pad : b*i≤t := by
    rw [Nat.add_mul,Nat.one_mul] at enough
    omega
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at first
  have eq : b*(((p-q)*t-i)+i)=b*((p-q)*t) := by rw [Nat.sub_add_cancel fit]
  rw [Nat.mul_add] at eq
  exact (Nat.mul_le_mul_left a (Nat.sub_le (p*t) i)).trans (by omega)

theorem remove_fixed_cost (u v P Q D B E : ℕ) (qpos : 0<Q)
    (gap : u*Q<v*P) (cut : P*D≤Q*B+E) (room : v*E≤D) :
    u*D≤v*B := by
  have lower := Nat.mul_le_mul_right D (show u*Q+1≤v*P by omega)
  have upper := Nat.mul_le_mul_left v cut
  rw [Nat.add_mul,Nat.one_mul] at lower
  rw [Nat.mul_add] at upper
  have e1 : (u*Q)*D=(u*D)*Q := by ac_rfl
  have e2 : (v*P)*D=v*(P*D) := Nat.mul_assoc ..
  have e3 : v*(Q*B)=(v*B)*Q := by ac_rfl
  rw [e1,e2] at lower
  rw [e3] at upper
  exact Nat.le_of_mul_le_mul_right (show (u*D)*Q≤(v*B)*Q by omega) qpos

end Erdos77OffProfile

#print axioms Erdos77OffProfile.choose_ratio
#print axioms Erdos77OffProfile.fixed_fraction
#print axioms Erdos77OffProfile.remove_fixed_cost
