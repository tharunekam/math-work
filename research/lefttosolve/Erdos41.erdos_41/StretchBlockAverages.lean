module
prelude
public import StretchCounting

@[expose] public section
namespace Erdos41.StretchBlockAverages
open StretchCounting

/-- The ceiling of X/(b+1) retains an upper charge in integer credits.
Its normalization by X dominates the true inverse exceptional count. -/
theorem ceil_inverse (m b r X : Nat) (lengths : List Nat) (total : b+lengths.sum=m)
    (many : lengths.length≤b+1) (volume : m*m*r=X) :
    (X+b)/(b+1)≤4*r*squares lengths+2*r*m := by
  let Y := 4*r*squares lengths+2*r*m
  have le := Nat.mul_le_mul_right r (inverse_budget m b lengths total many)
  have eq : m^2*r=X := by rw [←volume]; grind only
  have turn : (4*(b+1)*squares lengths+2*(b+1)*m)*r=Y*(b+1) := by dsimp only [Y]; grind only
  rw [eq,turn] at le
  by_cases yes : (X+b)/(b+1)≤Y
  · exact yes
  · have large := Nat.mul_le_mul_right (b+1) (show Y+1≤(X+b)/(b+1) by omega)
    rw [Nat.succ_mul] at large
    have budget := Nat.div_mul_le_self (X+b) (b+1)
    omega

def powerSum (q : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => powerSum q n+q^(n+1)

theorem power_sum (q n : Nat) (base : 2≤q) : powerSum q n≤2*q^n := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    have order := Nat.mul_le_mul_right (q^n) base
    have eq : q*q^n=q^(n+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [eq] at order
    change powerSum q n+q^(n+1)≤2*q^(n+1)
    omega

/-- For exponents v=u−j the two rounding-error weights are proportional
to 2^j and 8^j. If 3b≤u, all their sums on 0≤j≤b fit twice X. -/
theorem rounding (u b : Nat) (short : 3*b≤u) :
    2^u*powerSum 2 b≤2*(2^u*2^u) ∧ 2^u*powerSum 8 b≤2*(2^u*2^u) := by
  have endTwo : 2^b≤2^u := Nat.pow_le_pow_right (by decide) (by omega)
  have endEight : 8^b≤2^u := by
    change (2^3)^b≤2^u
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) short
  have apply_ (q : Nat) (lo : 2≤q) (top : q^b≤2^u) : 2^u*powerSum q b≤2*(2^u*2^u) := by
    have b1 := Nat.le_trans (power_sum q b lo) (Nat.mul_le_mul_left 2 top)
    have b2 := Nat.mul_le_mul_left (2^u) b1
    have commute : 2^u*(2*2^u)=2*(2^u*2^u) := by ac_rfl
    rwa [commute] at b2
  exact ⟨apply_ 2 (by decide) endTwo,apply_ 8 (by decide) endEight⟩

theorem geometry (u j : Nat) (ju : j≤u) :
    let m := 2^(u-j)
    let r := 4^j
    m*m*r=2^u*2^u ∧ r*m=2^u*2^j ∧ r*r*m=2^u*8^j := by
  let m := 2^(u-j)
  let t := 2^j
  have combine : m*t=2^u := by dsimp only [m,t]; rw [←Nat.pow_add,show u-j+j=u by omega]
  have square : 4^j=t*t := by dsimp only [t]; rw [←Nat.mul_pow]
  have cube : 8^j=t*t*t := by dsimp only [t]; rw [←Nat.mul_pow,←Nat.mul_pow]
  change m*m*4^j=2^u*2^u ∧ 4^j*m=2^u*t ∧ 4^j*4^j*m=2^u*8^j
  rw [square,cube,←combine]
  exact ⟨by ac_rfl,by ac_rfl,by ac_rfl⟩

end Erdos41.StretchBlockAverages
#print axioms Erdos41.StretchBlockAverages.ceil_inverse
#print axioms Erdos41.StretchBlockAverages.rounding
#print axioms Erdos41.StretchBlockAverages.geometry
