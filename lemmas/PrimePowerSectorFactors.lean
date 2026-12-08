import Init

namespace PrimePowerSectorFactors

/-- Signed Aurifeuillean factor; the two choices of sign are 1 and -1. -/
def factor (sign : Int) (m : Nat) : Int :=
  (2 : Int)^m + sign * (2 : Int)^((m+1)/2) + 1

private theorem signed_square {s : Int} {m : Nat}
    (hs : s*s=1) (hm : m%2=1) :
    (s*(2:Int)^((m+1)/2))*(s*(2:Int)^((m+1)/2))=2*(2:Int)^m := by
  let n := (m+1)/2
  have hn : n+n=m+1 := by dsimp [n]; omega
  have heq : (2:Int)^n * 2^n = 2^m * 2 := by
    rw [← Int.pow_add, hn, Int.pow_succ]
  change (s*2^n)*(s*2^n)=2*2^m
  calc
    _ = (s*s)*((2:Int)^n*2^n) := by ac_rfl
    _ = _ := by rw [hs, heq]; grind

/-- The two factors at an odd index multiply to 2^(2*m)+1. -/
theorem factorization {s : Int} {m : Nat} (hs : s*s=1) (hm : m%2=1) :
    factor s m * factor (-s) m = (2:Int)^(m+m)+1 := by
  have hh := signed_square hs hm
  unfold factor
  rw [Int.pow_add]
  grind

private theorem fourth_power {a v : Int} (hv : v*v=2*a) (j : Nat) :
    ∃ w : Int, a^(4*j)=1+(a+v+1)*w := by
  let f := a+v+1
  let t := (a-v+1)*(a^2-1)
  have h4 : a^4=1+f*t := by dsimp [f,t]; grind
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w*a^4+t, ?_⟩
    rw [Nat.mul_succ, Int.pow_add, hw]
    change (1+f*w)*a^4=1+f*(w*a^4+t)
    grind

private theorem odd_index (s : Int) (m u : Nat) :
    factor s (m*(2*u+1)) =
      ((2:Int)^m)^(2*u+1) + (s*2^((m+1)/2))*((2:Int)^m)^u + 1 := by
  have e : m*(2*u+1)+1 = (m+1)+2*(m*u) := by grind
  have he : (m*(2*u+1)+1)/2=(m+1)/2+m*u := by omega
  unfold factor
  rw [he, Int.pow_add, Int.pow_mul, Int.pow_mul]
  ac_rfl

private theorem lift_one {a v : Int} (hv : v*v=2*a) (j : Nat) :
    a+v+1 ∣ a^(2*(4*j)+1) + v*a^(4*j)+1 := by
  obtain ⟨w,hw⟩ := fourth_power hv j
  have hpow : a^(2*(4*j)+1)=a^(4*j)*a^(4*j)*a := by
    rw [show 2*(4*j)+1 = (4*j+4*j)+1 by omega, Int.pow_succ, Int.pow_add]
  rw [hpow,hw]
  refine ⟨1+w*((2+(a+v+1)*w)*a+v), ?_⟩
  grind

private theorem lift_three {a v : Int} (hv : v*v=2*a) (j : Nat) :
    a+v+1 ∣ a^(2*(4*j+1)+1) - v*a^(4*j+1)+1 := by
  obtain ⟨w,hw⟩ := fourth_power hv j
  have hpow : a^(2*(4*j+1)+1)=a^(4*j)*a^(4*j)*a^3 := by
    rw [show 2*(4*j+1)+1 = (4*j+4*j)+3 by omega, Int.pow_add, Int.pow_add]
  rw [hpow, Int.pow_succ a (4*j), hw]
  refine ⟨(a+1)*(a-v+1)-a+w*((2+(a+v+1)*w)*a^3-v*a), ?_⟩
  clear hw hpow j
  grind

/-- A multiplier congruent to 1 modulo 8 preserves the signed factor. -/
theorem factor_dvd_same_mod_eight_one {s : Int} {m p : Nat}
    (hs : s*s=1) (hm : m%2=1) (hp : p%8=1) :
    factor s m ∣ factor s (m*p) := by
  let j := p/8
  have eqp : p=2*(4*j)+1 := by dsimp [j]; omega
  conv => rhs; rw [eqp, odd_index]
  exact lift_one (signed_square hs hm) j

/-- A multiplier congruent to 3 modulo 8 exchanges the signed factors. -/
theorem factor_dvd_opposite_mod_eight_three {s : Int} {m p : Nat}
    (hs : s*s=1) (hm : m%2=1) (hp : p%8=3) :
    factor s m ∣ factor (-s) (m*p) := by
  let j := p/8
  have eqp : p=2*(4*j+1)+1 := by dsimp [j]; omega
  conv => rhs; rw [eqp, odd_index]
  have h := lift_three (signed_square hs hm) j
  simpa only [factor, Int.neg_mul, Int.sub_eq_add_neg] using h

end PrimePowerSectorFactors
