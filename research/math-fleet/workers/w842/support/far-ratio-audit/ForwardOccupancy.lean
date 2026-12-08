import Init

namespace Erickson.Occupancy

/-- Ordered choices of k distinct slots from a population of size n. -/
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => falling n k * (n-k)

/-- The extra regular label increases a falling product by at most a
factor (a+1)/a per occupied label. -/
theorem regular_step {n a k : Nat} (room : a+k ≤ n) :
    falling (n+1) k * a^k ≤ falling n k * (a+1)^k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    have step : (n+1-k)*a ≤ (n-k)*(a+1) := by
      have eq : n+1-k = n-k+1 := by omega
      rw [eq,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    simp only [falling,Nat.pow_succ]
    calc
      _ = (falling (n+1) k * a^k) * ((n+1-k)*a) := by ac_rfl
      _ ≤ (falling n k * (a+1)^k) * ((n-k)*(a+1)) := Nat.mul_le_mul (ih (by omega)) step
      _ = _ := by ac_rfl

/-- Increasing the slot population by six increases an r-position falling
product by at least (m+6)/m per position. -/
theorem slot_step {m r : Nat} (room : r ≤ m) :
    falling m r * (m+6)^r ≤ falling (m+6) r * m^r := by
  induction r with
  | zero => simp [falling]
  | succ r ih =>
    have step : (m-r)*(m+6) ≤ (m+6-r)*m := by
      have eq : m+6-r = m-r+6 := by omega
      rw [eq,Nat.mul_add,Nat.add_mul,Nat.mul_comm 6 m]
      have := Nat.mul_le_mul_right 6 (Nat.sub_le m r)
      omega
    simp only [falling,Nat.pow_succ]
    calc
      _ = (falling m r*(m+6)^r) * ((m-r)*(m+6)) := by ac_rfl
      _ ≤ (falling (m+6) r*m^r) * ((m+6-r)*m) := Nat.mul_le_mul (ih (by omega)) step
      _ = _ := by ac_rfl

def occupied (n : Nat) (counts : List Nat) := (counts.map (falling n)).prod

theorem regular_roles (n a : Nat) (counts : List Nat)
    (room : ∀ k ∈ counts, a+k ≤ n) :
    occupied (n+1) counts * a^counts.sum ≤ occupied n counts * (a+1)^counts.sum := by
  induction counts with
  | nil => simp [occupied]
  | cons k rest ih =>
    have head := regular_step (room k (by simp))
    have tail := ih (fun j hj => room j (by simp [hj]))
    simp only [occupied,List.map_cons,List.prod_cons,List.sum_cons,Nat.pow_add]
    calc
      _ = (falling (n+1) k*a^k) * (occupied (n+1) rest*a^rest.sum) := by unfold occupied; ac_rfl
      _ ≤ (falling n k*(a+1)^k) * (occupied n rest*(a+1)^rest.sum) := Nat.mul_le_mul head tail
      _ = _ := by unfold occupied; ac_rfl

private theorem trans_ratio {a b c d e f : Nat} (pos : 0 < d)
    (ab : a*d ≤ b*c) (cd : c*f ≤ d*e) : a*f ≤ b*e := by
  have h : a*f*d ≤ b*e*d := by
    calc
      a*f*d = (a*d)*f := by ac_rfl
      _ ≤ (b*c)*f := Nat.mul_le_mul_right f ab
      _ = b*(c*f) := by ac_rfl
      _ ≤ b*(d*e) := Nat.mul_le_mul_left b cd
      _ = b*e*d := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h pos

private theorem two_to_three {a m : Nat} (bound : m ≤ 9*a) :
    (a+1)^2 * m^3 ≤ a^2 * (m+6)^3 := by
  have line : 2*a*m^3 ≤ 18*a^2*m^2 := by
    calc
      _ = (2*a*m^2)*m := by grind
      _ ≤ (2*a*m^2)*(9*a) := Nat.mul_le_mul_left _ bound
      _ = _ := by grind
  have square : m*m ≤ (9*a)*(9*a) := Nat.mul_le_mul bound bound
  have cubic : m^3 ≤ 108*a^2*m := by
    calc
      _ = m*(m*m) := by grind
      _ ≤ m*((9*a)*(9*a)) := Nat.mul_le_mul_left _ square
      _ = 81*(a^2*m) := by grind
      _ ≤ 108*(a^2*m) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by grind
  have left : (a+1)^2*m^3 = a^2*m^3 + 2*a*m^3 + m^3 := by grind
  have right : a^2*(m+6)^3 = a^2*m^3 + 18*a^2*m^2 + 108*a^2*m + 216*a^2 := by grind
  omega

private theorem power_ratio {a m r u : Nat} (pos : 0<a) (bound : m≤9*a) (small : u≤2*r) :
    (a+1)^u*m^(3*r) ≤ a^u*(m+6)^(3*r) := by
  have full : (a+1)^(2*r)*m^(3*r) ≤ a^(2*r)*(m+6)^(3*r) := by
    simpa only [Nat.mul_pow, ←Nat.pow_mul] using Nat.pow_le_pow_left (two_to_three bound) r
  let v := 2*r-u
  have eq : u+v=2*r := by dsimp [v]; omega
  have h : ((a+1)^u*m^(3*r))*a^v ≤ (a^u*(m+6)^(3*r))*a^v := by
    calc
      _ ≤ ((a+1)^u*m^(3*r))*(a+1)^v :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) v)
      _ = (a+1)^(2*r)*m^(3*r) := by rw [←eq,Nat.pow_add]; ac_rfl
      _ ≤ _ := full
      _ = _ := by rw [←eq,Nat.pow_add]; ac_rfl
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos pos)

/-- For an occupancy pattern with at most 2r labels in all, each nonzero
term of the four-role expectation decreases as q increases by one.
The three uniform-subset denominators appear as the cube of a falling
product. Factorials and fixed seven-slot factors cancel in the comparison. -/
theorem step {q extra r : Nat} (counts : List Nat) (enough : extra+r < q)
    (slope : 10*extra+9*r ≤ 3*q) (perRole : ∀ k ∈ counts, k ≤ r)
    (dense : counts.sum ≤ 2*r) :
    occupied (q-extra+1) counts * (falling (6*q+extra) r)^3 ≤
      occupied (q-extra) counts * (falling (6*q+extra+6) r)^3 := by
  let n := q-extra
  let a := n-r
  let m := 6*q+extra
  have apos : 0<a := by dsimp [a,n]; omega
  have mpos : 0<m := by dsimp [m]; omega
  have bound : m≤9*a := by dsimp [m,a,n]; omega
  have head := regular_roles n a counts (by
    intro k hk
    have := perRole k hk
    dsimp [a,n]
    omega)
  have rat := power_ratio (m:=m) apos bound dense
  have first := trans_ratio (Nat.pow_pos apos) head rat
  have room : r ≤ m := by dsimp [m]; omega
  have slots : (m+6)^(3*r) * (falling m r)^3 ≤ m^(3*r) * (falling (m+6) r)^3 := by
    calc
      _ = (falling m r*(m+6)^r)^3 := by
        simp only [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm r 3]; ac_rfl
      _ ≤ (falling (m+6) r*m^r)^3 := Nat.pow_le_pow_left (slot_step room) 3
      _ = _ := by
        simp only [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm r 3]; ac_rfl
  exact trans_ratio (Nat.pow_pos mpos) first slots


end Erickson.Occupancy
#print axioms Erickson.Occupancy.step
