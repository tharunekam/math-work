module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Data.Int.OfNat
public import Init.ByCases
public import Init.Omega
public import Init.Grind

@[expose] public section
namespace Erdos41.MomentGraftPrice

/-- Absorb the fixed boundary allowance into the old-row cubic budget. -/
theorem enlarge (p m K L : Nat) (hp : 0 < p) (h : m^3 ≤ L*p) :
    (m+K)^3 ≤ (8*(L+K^3))*p := by
  have small : K^3 ≤ K^3*p := by
    have w := Nat.mul_le_mul_left (K^3) (show 1≤p by omega)
    simpa only [Nat.mul_one] using w
  have co : L*p+K^3*p=(L+K^3)*p := (Nat.add_mul _ _ _).symm
  by_cases hmk : m≤K
  · have w := Nat.pow_le_pow_left (show m+K≤2*K by omega) 3
    have c : (2*K)^3=8*(K^3) := by grind
    have d : (8*(L+K^3))*p=8*((L+K^3)*p) := Nat.mul_assoc _ _ _
    omega
  · have w := Nat.pow_le_pow_left (show m+K≤2*m by omega) 3
    have c : (2*m)^3=8*(m^3) := by grind
    have d : (8*(L+K^3))*p=8*((L+K^3)*p) := Nat.mul_assoc _ _ _
    omega

/-- The fresh chart's finite interval bound and an old cubic counting bound
force the fourth power of the prime to be bounded by a constant times D^3. -/
theorem sharp_power (p m K L a D : Nat) (hp : 0<p) (hk : 0<K)
    (old : m^3≤L*p)
    (fresh : (m+2*K)*p^2≤K*(p^2+a))
    (price : a≤D*(2*(m+K))^3) :
    p^4≤(8*K*D)^3*(8*(L+K^3))^2 := by
  let M:=m+K
  let T:=8*(L+K^3)
  have size : M^3≤T*p := enlarge p m K L hp old
  have ep : (m+2*K)*p^2=M*p^2+K*p^2 := by dsimp [M]; grind
  have ea : K*(p^2+a)=K*p^2+K*a := Nat.mul_add _ _ _
  have v : M*p^2≤K*a := by omega
  have vp := Nat.mul_le_mul_left K price
  have eq : K*(D*(2*(m+K))^3)=M*((8*K*D)*M^2) := by dsimp [M]; grind
  have pos : 0<M := by dsimp [M]; omega
  have c := Nat.le_of_mul_le_mul_left (show M*p^2≤M*((8*K*D)*M^2) by omega) pos
  have pow := Nat.pow_le_pow_left c 3
  have sq := Nat.pow_le_pow_left size 2
  have weighted := Nat.mul_le_mul_left ((8*K*D)^3) sq
  have left : (p^2)^3=p^2*p^4 := by grind
  have mid : ((8*K*D)*M^2)^3=(8*K*D)^3*(M^3)^2 := by grind
  have right : (8*K*D)^3*(T*p)^2=p^2*((8*K*D)^3*T^2) := by grind
  exact Nat.le_of_mul_le_mul_left
    (show p^2*p^4≤p^2*((8*K*D)^3*T^2) by omega) (Nat.pow_pos hp)

/-- Integer polynomial identity certifying the two double roots in the branch
fiber of the tetrahedral degree-four rational function. -/
theorem tetrahedral (x : Int) :
    x*(x+8)^3-64*(x-1)^3=(x^2-20*x-8)^2 := by grind

end Erdos41.MomentGraftPrice

#print axioms Erdos41.MomentGraftPrice.enlarge
#print axioms Erdos41.MomentGraftPrice.sharp_power
#print axioms Erdos41.MomentGraftPrice.tetrahedral
