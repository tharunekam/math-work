import W51WallImageDensity

/-! A dyadic epsilon statement of the limiting density, entirely in
natural-number arithmetic. The threshold depends only on k and the
requested precision and works for every temporal forcing history. -/
namespace W51.WallImageLimit

open W51.WallImageDensity

private theorem bernoulli (s n : Nat) : (s+n)*s^n≤s*(s+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have one : (s+n+1)*s≤(s+n)*(s+1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    calc
      (s+(n+1))*s^(n+1) = ((s+n+1)*s)*s^n := by
        rw [Nat.pow_succ,show s+(n+1)=s+n+1 by omega]
        ac_rfl
      _ ≤ ((s+n)*(s+1))*s^n := Nat.mul_le_mul_right _ one
      _ = ((s+n)*s^n)*(s+1) := by ac_rfl
      _ ≤ (s*(s+1)^n)*(s+1) := Nat.mul_le_mul_right _ ih
      _ = s*(s+1)^(n+1) := by rw [Nat.pow_succ,Nat.mul_assoc]

private theorem block (s : Nat) (pos : 0<s) : 2*s^s≤(s+1)^s := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    s*(2*s^s) = (s+s)*s^s := by rw [← Nat.mul_assoc,show s*2=s+s by omega]
    _ ≤ s*(s+1)^s := bernoulli s s

private theorem geometric (q c m : Nat) (two : 2≤q) (large : c*(q-1)≤m) :
    2^c*(q-1)^m≤q^m := by
  let s := q-1
  have eq : s+1=q := by dsimp [s]; omega
  have step : 2*s^s≤q^s := by rw [← eq]; exact block s (by dsimp [s]; omega)
  have powered := Nat.pow_le_pow_left step c
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at powered
  have ge : s*c≤m := by simpa only [s,Nat.mul_comm c (q-1)] using large
  let d := m-s*c
  have total : m=s*c+d := by dsimp [d]; omega
  change 2^c*s^m≤q^m
  rw [total,Nat.pow_add,Nat.pow_add]
  calc
    2^c*(s^(s*c)*s^d) = (2^c*s^(s*c))*s^d := by rw [Nat.mul_assoc]
    _ ≤ q^(s*c)*q^d := Nat.mul_le_mul powered (Nat.pow_le_pow_left (by dsimp [s]; omega) d)

/-- The fraction of width M+k outputs represented by width-M finite
inputs lies between 4^(-k) and 4^(-k)+2^(-c). The displayed
cross-multiplication avoids a separate real analysis dependency. -/
theorem dyadic_limit (w : Nat → Bool) (M k c : Nat) (positive : 0<k)
    (threshold : c*(2^(5*k)-1)*(5*k)≤M+k) :
    2^M≤(outputs w M k).length*2^k ∧
    2^c*((outputs w M k).length*2^k-2^M)≤2^(M+k)*2^k := by
  let L := 5*k
  let q := 2^L
  let m := (M+k)/L
  let r := (M+k)%L
  have pos : 0<L := by dsimp [L]; omega
  have two : 2≤q := Nat.pow_le_pow_right Nat.zero_lt_two (show 1≤L by omega)
  have large : c*(q-1)≤m := (Nat.le_div_iff_mul_le pos).mpr threshold
  have width : M+k=r+5*k*m := (Nat.mod_add_div (M+k) L).symm
  have power : 2^(M+k)=2^r*q^m := by
    rw [width,Nat.pow_add,Nat.pow_mul]
  obtain ⟨low,high⟩ := image_sandwich w M k m r positive width
  have err : (outputs w M k).length*2^k-2^M≤(2^r*(q-1)^m)*2^k := by
    change (outputs w M k).length*2^k≤2^M+(2^r*(q-1)^m)*2^k at high
    omega
  have cap : 2^c*(2^r*(q-1)^m)≤2^(M+k) := by
    rw [power]
    calc
      2^c*(2^r*(q-1)^m) = 2^r*(2^c*(q-1)^m) := by ac_rfl
      _ ≤ 2^r*q^m := Nat.mul_le_mul_left _ (geometric q c m two large)
  refine ⟨low,?_⟩
  calc
    2^c*((outputs w M k).length*2^k-2^M) ≤ 2^c*((2^r*(q-1)^m)*2^k) := Nat.mul_le_mul_left _ err
    _ = (2^c*(2^r*(q-1)^m))*2^k := by rw [Nat.mul_assoc]
    _ ≤ 2^(M+k)*2^k := Nat.mul_le_mul_right _ cap

#print axioms dyadic_limit
end W51.WallImageLimit
