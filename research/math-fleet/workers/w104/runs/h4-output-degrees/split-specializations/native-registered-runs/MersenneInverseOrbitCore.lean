module
public import Init

@[expose] public section

namespace MathFleet.W104.Mersenne

private theorem square_pred (a : Nat) : ((a+1)*(a+1)) % (a+2) = 1 := by
  have hh : (a+1)*(a+1) = a*(a+2)+1 := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.add_assoc]
  rw [hh, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem gcd_order_pred_square (q : Nat) (hq : 3 ≤ q) :
    ((q-2)*(q-2)) % (q-1) = 1 := by
  have he : q-2 = q-3+1 := by omega
  have hm : q-1 = q-3+2 := by omega
  rw [he, hm]
  exact square_pred (q-3)

/-- Every rotation or rotated reciprocal of the last run is itself a rotation
of the ordinary inverse exponent. The shift is allowed to be unreduced. -/
theorem inverse_shift_of_last_run {n k d j : Nat} (hn : 2 ≤ n) (hk : k+1=n)
    (hd : d < 2^n-1)
    (rot : d = (2^j*(2^k-1)) % (2^n-1) ∨
      (d*(2^k-1)) % (2^n-1) = 2^j) :
    ∃ i : Nat, d = (2^i*(2^n-2)) % (2^n-1) := by
  let m := 2^n-1
  let e := 2^n-2
  let r := 2^k-1
  change d = (2^j*r)%m ∨ (d*r)%m = 2^j at rot
  have hpow : (2:Nat)^n = 2^k*2 := by rw [← hk, Nat.pow_succ]
  have hfour : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hkpos := Nat.two_pow_pos k
  have hr : r < m := by dsimp [r,m]; omega
  have dbl : 2*r=e := by dsimp [e,r]; rw [Nat.mul_sub, Nat.mul_one, hpow, Nat.mul_comm 2]
  have hper : (2^n)%m=1 := by
    have sq : 2^n=m+1 := by dsimp [m]; omega
    have h1 : 1 < m := by dsimp [m]; omega
    calc
      (2^n)%m = (m+1)%m := congrArg (· % m) sq
      _ = 1 := by rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
  have base : (2^k*e)%m = r := by
    rw [← dbl, ← Nat.mul_assoc, ← hpow, ← Nat.mod_mul_mod, hper,
      Nat.one_mul, Nat.mod_eq_of_lt hr]
  have sq : (e*e)%m=1 := gcd_order_pred_square (2^n) (by omega)
  rcases rot with h | h
  · refine ⟨j+k, h.trans ?_⟩
    rw [← base, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.pow_add]
  · have hprod : (d*e)%m = (2^(j+1))%m := by
      rw [← dbl, Nat.mul_comm 2 r, ← Nat.mul_assoc, ← Nat.mod_mul_mod,
        h, Nat.pow_succ]
    have hshift : ((d*e)*e)%m=(2^(j+1)*e)%m := by
      rw [← Nat.mod_mul_mod (d*e) e, hprod, Nat.mod_mul_mod]
    have hback : ((d*e)*e)%m=d := by
      rw [Nat.mul_assoc, ← Nat.mul_mod_mod, sq, Nat.mul_one, Nat.mod_eq_of_lt hd]
    exact ⟨j+1, hback.symm.trans hshift⟩

#print axioms inverse_shift_of_last_run
end MathFleet.W104.Mersenne
