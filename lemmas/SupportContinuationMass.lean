import Init
import Init.Omega

/-! Exact comparison for the remaining ordinary support, and the reciprocal
mass of any decreasing supplier-chain partition, in cleared denominators. -/
namespace Erdos1052.SupportContinuationMass


/-- In a chain read from the leaf upwards, p'-1 is at least twice p-1.
For integral reciprocal costs at one common denominator the cost halves. -/
theorem cost_halves {p q c d scale : Nat} (positive : 0 < p-1)
    (grow : 2*(p-1) ≤ q-1) (pCost : (p-1)*c = scale) (qCost : (q-1)*d = scale) :
    2*d ≤ c := by
  apply Nat.le_of_mul_le_mul_left (c:=p-1) _ positive
  calc
    _ = (2*(p-1))*d := by ac_rfl
    _ ≤ (q-1)*d := Nat.mul_le_mul_right _ grow
    _ = _ := qCost.trans pCost.symm

def Halves (c : Nat) : List Nat → Prop
  | [] => True
  | d :: later => 2*d ≤ c ∧ Halves d later

/-- A supplier chain with successive halving costs costs at most twice its root charge. -/
theorem chain_mass (c : Nat) (later : List Nat)
    (halves : Halves c later) :
    (c::later).sum ≤ 2*c := by
  induction later generalizing c with
  | nil => simp; omega
  | cons d ds ih =>
    have step : 2*d ≤ c := halves.1
    have rest := ih d halves.2
    change c+(d::ds).sum ≤ 2*c
    omega

/-- A cleared residual Euler-product bound is incompatible with a strict
mass deficit. Here n/d is the remaining Euler factor and maxNum/maxDen
bounds both exceptional factors together. The existing
Force8191Euler.product_bound supplies the residual cap. -/
theorem exclude {coreNum coreDen exNum exDen maxNum maxDen L U n d : Nat}
    (hp : 0 < d) (hex : 0 < exDen)
    (b : (L-U)*n ≤ L*d)
    (exceptional : exNum*maxDen ≤ maxNum*exDen)
    (short : coreNum*maxNum*L < (2*coreDen*maxDen)*(L-U))
    (balance : coreNum*exNum*n = 2*coreDen*exDen*d) : False := by
  have h1 := Nat.mul_le_mul_left (coreNum*n) exceptional
  have h2 : (2*coreDen*exDen*d)*maxDen ≤ (coreNum*maxNum*exDen)*n := by
    calc
      _ = (coreNum*n)*(exNum*maxDen) := by rw [← balance]; ac_rfl
      _ ≤ (coreNum*n)*(maxNum*exDen) := h1
      _ = _ := by ac_rfl
  have h3 := Nat.mul_le_mul_right (L-U) h2
  have h4 := Nat.mul_le_mul_left (coreNum*maxNum*exDen) b
  have h5 := Nat.mul_lt_mul_of_pos_right short (Nat.mul_pos hex hp)
  have contra : (2*coreDen*maxDen)*(L-U)*(exDen*d) ≤
      coreNum*maxNum*L*(exDen*d) := by
    calc
      _ = ((2*coreDen*exDen*d)*maxDen)*(L-U) := by ac_rfl
      _ ≤ ((coreNum*maxNum*exDen)*n)*(L-U) := h3
      _ = (coreNum*maxNum*exDen)*((L-U)*n) := by ac_rfl
      _ ≤ (coreNum*maxNum*exDen)*(L*d) := h4
      _ = _ := by ac_rfl
  exact Nat.not_lt_of_ge contra h5

end Erdos1052.SupportContinuationMass
