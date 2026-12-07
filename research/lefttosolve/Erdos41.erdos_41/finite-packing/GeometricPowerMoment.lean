module
prelude
public import SignedCellSequence
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Data.Int.OfNat

@[expose] public section
namespace Erdos41.GeometricPowerMoment
open SignedCellSequence

def atom (a b M k d : Nat) := a^(k*d)*b^(9*M-k*d)

theorem telescope (a b : Nat) (ab : a≤b) (y : Nat → Nat) (M : Nat)
    (step : ∀d<M,b*y (d+1)=a*y d) :
    (b-a)*total y (M+1)+a*y M=b*y 0 := by
  let c := b-a
  have eq : a+c=b := by dsimp only [c]; omega
  induction M with
  | zero =>
    change c*(0+y 0)+a*y 0=b*y 0
    rw [←eq]; grind
  | succ M ih =>
    have before := ih (fun d hd => step d (by omega))
    have add := step M (Nat.lt_succ_self M)
    calc
      _ = (b-a)*total y (M+1)+(a+c)*y (M+1) := by
        rw [total]; change c*(_+_)+_=_; grind
      _ = (b-a)*total y (M+1)+a*y M := by rw [eq,add]
      _ = b*y 0 := before

theorem endpoints (a b M k z : Nat) (ab : a≤b) (kp : 0<k) (k9 : k≤9)
    (zp : 0<z) (tail : z*a^(M+1)≤b^(M+1)) :
    let X := b^(9*M)
    let G := b^k-a^k
    let S := total (atom a b M k) (M+1)
    G*S≤b^k*X ∧ (z-1)*(b^k*X)≤z*(G*S) := by
  have room (d : Nat) (dm : d≤M) : k*d≤9*M := Nat.mul_le_mul k9 dm
  have step (d : Nat) (dm : d<M) : b^k*atom a b M k (d+1)=a^k*atom a b M k d := by
    unfold atom
    have up : a^(k*(d+1))=a^k*a^(k*d) := by rw [←Nat.pow_add]; congr 1; grind
    have down : b^(9*M-k*d)=b^k*b^(9*M-k*(d+1)) := by
      rw [←Nat.pow_add]; congr 1
      have safe := room (d+1) (by omega)
      rw [Nat.mul_add,Nat.mul_one] at safe ⊢
      omega
    rw [up,down]; grind
  have all := telescope (a^k) (b^k) (Nat.pow_le_pow_left ab k) (atom a b M k) M step
  have start : atom a b M k 0=b^(9*M) := by simp [atom]
  rw [start] at all
  have za : z≤z^k := by
    have h := Nat.pow_le_pow_right zp (show 1≤k by omega)
    simpa only [Nat.pow_one] using h
  have last : z*(a^k*atom a b M k M)≤b^k*b^(9*M) := by
    have raw := Nat.pow_le_pow_left tail k
    rw [Nat.mul_pow] at raw
    let w := b^(9*M-k*M)
    have norm (c : Nat) : (c^(M+1))^k=c^k*c^(k*M) := by
      rw [←Nat.pow_mul,←Nat.pow_add]; congr 1; grind
    rw [norm,norm] at raw
    have full : b^(k*M)*w=b^(9*M) := by
      dsimp only [w]; rw [←Nat.pow_add]; congr 1; have h := room M (Nat.le_refl _); omega
    change z*(a^k*(a^(k*M)*w))≤b^k*b^(9*M)
    calc
      _ = (z*(a^k*a^(k*M)))*w := by grind
      _ ≤ (z^k*(a^k*a^(k*M)))*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ za)
      _ ≤ (b^k*b^(k*M))*w := Nat.mul_le_mul_right _ raw
      _ = _ := by rw [Nat.mul_assoc,full]
  constructor
  · omega
  · have both := congrArg (z*·) all
    rw [Nat.mul_add] at both
    rw [Nat.sub_mul,Nat.one_mul]
    omega

end Erdos41.GeometricPowerMoment
#print axioms Erdos41.GeometricPowerMoment.endpoints
