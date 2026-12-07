module
prelude
public import Init.Data.Int.DivMod.Lemmas
public import Init.RCases
public import Init.Omega

public section
namespace Erdos39.StationaryDigit

/-- The integer polynomial between successive reductions modulo the doubled prime. -/
@[expose] def value (b x : Int) := 4*x*x+b*x

private theorem difference (b x y : Int) :
    value b y-value b x = (y-x)*(4*(x+y)+b) := by
  unfold value
  simp only [Int.mul_add, Int.sub_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega

private theorem increasing {b x y : Int} (hxy : x≤y) (hs : 0≤8*x+b) :
    value b x ≤ value b y := by
  have h := Int.mul_nonneg (show 0≤y-x by omega) (show 0≤4*(x+y)+b by omega)
  rw [← difference] at h
  omega

private theorem decreasing {b x y : Int} (hxy : x≤y) (hs : 8*y+b≤0) :
    value b y ≤ value b x := by
  have h := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤y-x by omega)
    (show 4*(x+y)+b≤0 by omega)
  rw [← difference] at h
  omega

/-- Endpoint checks on either side of the stationary point certify every
integer in the interval, including both endpoints. -/
theorem window {b a x z q w k : Int} (ha : a≤x) (hz : x≤z)
    (hs : 8*z+b≤0 ∨ 0≤8*a+b) (hw : w≤q)
    (hlo : k*q ≤ min (value b a) (value b z))
    (hhi : max (value b a) (value b z) < k*q+w) : value b x % q < w := by
  have bounds : k*q ≤ value b x ∧ value b x < k*q+w := by
    rcases hs with h | h
    · have h₁ := decreasing (b:=b) ha (by omega)
      have h₂ := decreasing (b:=b) hz h
      omega
    · have h₁ := increasing (b:=b) ha h
      have h₂ := increasing (b:=b) hz (by omega)
      omega
  let d := value b x-k*q
  have he : value b x = d+k*q := by dsimp [d]; omega
  have h₁ : 0≤d := by dsimp [d]; omega
  have h₂ : d<w := by dsimp [d]; omega
  rw [he,Int.add_mul_emod_self_right,Int.emod_eq_of_lt h₁ (Int.lt_of_lt_of_le h₂ hw)]
  exact h₂

/-- Centering the original quadratic at an integer with 8s+1=kq+b produces
the exact small polynomial modulo q. -/
theorem centered {s k q b : Int} (h : 8*s+1=k*q+b) (t : Int) :
    (value 1 (s+t)-value 1 s)%q = value b t%q := by
  have he : value 1 (s+t)-value 1 s = value 0 t+(8*s+1)*t := by
    rw [difference, show s+t-s=t by omega, show 4*(s+(s+t))+1=4*t+(8*s+1) by omega,
      Int.mul_add, Int.mul_comm t (8*s+1)]
    unfold value
    rw [Int.zero_mul, Int.add_zero, Int.mul_comm t (4*t)]
  rw [he,h,Int.add_mul]
  have hh : value 0 t+(k*q*t+b*t)=value b t+(k*t)*q := by
    unfold value
    rw [Int.zero_mul,Int.add_zero]
    have hprod : k*q*t=k*t*q := by rw [Int.mul_assoc,Int.mul_comm q t,← Int.mul_assoc]
    rw [hprod]
    omega
  rw [hh,Int.add_mul_emod_self_right]

end Erdos39.StationaryDigit
