import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos132.CircleFourMeasurements

/-- Sharp integer accounting for small unsigned jumps in two different
distance-rank palettes; the signed jump has at most 2h+1 encodings. -/
theorem mixed_count (m s U V good : ℕ) (oldsize : m≤2*U) (newsize : m≤2*V)
    (short : m^2*s≤2*good)
    (codes : good≤8*(U*V)*(2*(8*U/m)+1)*(2*(8*V/m)+1)) :
    m^4*s≤5184*U^2*V^2 := by
  let J (Z : ℕ) := 2*(8*Z/m)+1
  have bound (Z : ℕ) (enough : m≤2*Z) : m*J Z≤18*Z := by
    have d := Nat.div_mul_le_self (8*Z) m
    calc
      m*J Z=2*((8*Z/m)*m)+m := by dsimp [J]; ring
      _≤18*Z := by omega
  calc
    m^4*s=(m^2*s)*m^2 := by ring
    _≤(2*good)*m^2 := Nat.mul_le_mul_right _ short
    _≤(2*(8*(U*V)*J U*J V))*m^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ codes)
    _=(16*U*V)*((m*J U)*(m*J V)) := by ring
    _≤(16*U*V)*((18*U)*(18*V)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (bound _ oldsize) (bound _ newsize))
    _=_ := by ring

/-- Two cyclic variation bounds each discard at most one quarter. -/
theorem joint_short (N U V badU badV good : ℕ) (up : 0<U) (vp : 0<V)
    (costU : 8*U*badU≤2*U*N) (costV : 8*V*badV≤2*V*N)
    (cover : N≤good+badU+badV) : N≤2*good := by
  have bound (Z bad : ℕ) (zp : 0<Z) (h : 8*Z*bad≤2*Z*N) : 4*bad≤N := by
    apply Nat.le_of_mul_le_mul_left (c:=2*Z) _ (by positivity)
    calc 2*Z*(4*bad)=8*Z*bad := by ring
         _≤_ := h
  have I := bound U badU up costU
  have J := bound V badV vp costV
  omega

theorem canonical_count (m s U V D F : ℕ) (result : m^4*s≤5184*U^2*V^2)
    (internal : U≤D+1) (bipartite : V≤D+1) (frequency : D<F) :
    m^4*s≤5184*F^4 := by
  have Ubound := internal.trans (by omega : D+1≤F)
  have Vbound := bipartite.trans (by omega : D+1≤F)
  calc
    m^4*s≤5184*U^2*V^2 := result
    _≤5184*F^2*F^2 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Ubound 2)) (Nat.pow_le_pow_left Vbound 2)
    _=_ := by ring

end Erdos132.CircleFourMeasurements
#print axioms Erdos132.CircleFourMeasurements.mixed_count
#print axioms Erdos132.CircleFourMeasurements.joint_short
#print axioms Erdos132.CircleFourMeasurements.canonical_count
