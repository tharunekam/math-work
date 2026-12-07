prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77CubeLevel

private theorem block (j : Nat) : 4*(13+j+1)*(16^9)^(13+j)≤(3^23)^(13+j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    let n := 13+j
    have advance : 4*(n+2)*16^9≤4*(n+1)*3^23 := by dsimp [n]; omega
    change 4*(n+1+1)*(16^9)^(n+1)≤(3^23)^(n+1)
    rw [Nat.pow_succ (16^9),Nat.pow_succ (3^23)]
    calc
      _ = (4*(n+2)*16^9)*(16^9)^n := by ac_rfl
      _ ≤ (4*(n+1)*3^23)*(16^9)^n := Nat.mul_le_mul_right _ advance
      _ = (4*(n+1)*(16^9)^n)*3^23 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem scale (k : Nat) (big : 117≤k) :
    2*(2*k/9+1)*16^k≤3^(k+2*(k-2*k/9)) := by
  let n := k/9
  let r := k%9
  let t := 2*k/9
  have nbig : 13≤n := by dsimp [n]; omega
  have useBlock := block (n-13)
  rw [show 13+(n-13)=n by omega] at useBlock
  have part : 9*n+r=k := by dsimp [n,r]; omega
  have exp : 23*n+(3*r-2*(2*r/9))=k+2*(k-t) := by dsimp [n,r,t]; omega
  have weight : 2*(t+1)≤4*(n+1) := by dsimp [t,n]; omega
  have residual : ∀ i : Fin 9, 16^(i:Nat)≤3^(3*(i:Nat)-2*(2*(i:Nat)/9)) := by decide
  have endBlock : 16^r≤3^(3*r-2*(2*r/9)) := residual ⟨r,by dsimp [r]; omega⟩
  have factor : 16^k=(16^9)^n*16^r := by rw [←part,Nat.pow_add,Nat.pow_mul]
  change 2*(t+1)*16^k≤3^(k+2*(k-t))
  calc
    _ ≤ 4*(n+1)*16^k := Nat.mul_le_mul_right _ weight
    _ = (4*(n+1)*(16^9)^n)*16^r := by rw [factor]; ac_rfl
    _ ≤ (3^23)^n*3^(3*r-2*(2*r/9)) := Nat.mul_le_mul useBlock endBlock
    _ = _ := by rw [←Nat.pow_mul,←Nat.pow_add,exp]

private theorem polynomial (n : Nat) : 2*(4+n+1)*(4+n)≤3^(4+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let t := 4+n
    have step : t+2≤3*t := by dsimp [t]; omega
    change 2*(t+1+1)*(t+1)≤3^(t+1)
    rw [Nat.pow_succ]
    calc
      _ = (t+2)*(2*(t+1)) := by ac_rfl
      _ ≤ (3*t)*(2*(t+1)) := Nat.mul_le_mul_right _ step
      _ = (2*(t+1)*t)*3 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem price (k L D : Nat) (big : 117≤k) (high : 3^k≤D)
    (localTrace : L*3^(2*(k-2*k/9))≤4^(2*k)) :
    (2*k/9+1)*(L+k)≤D := by
  let t := 2*k/9
  let e := 2*(k-t)
  have small := scale k big
  change 2*(t+1)*16^k≤3^(k+e) at small
  have bound : (2*((t+1)*L))*3^e≤D*3^e := by
    calc
      _ = 2*(t+1)*(L*3^e) := by ac_rfl
      _ ≤ 2*(t+1)*4^(2*k) := Nat.mul_le_mul_left _ localTrace
      _ = 2*(t+1)*16^k := by rw [Nat.pow_mul 4 2 k]
      _ ≤ 3^(k+e) := small
      _ = 3^k*3^e := Nat.pow_add ..
      _ ≤ _ := Nat.mul_le_mul_right _ high
  have left := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by decide))
  have poly := polynomial (k-4)
  rw [show 4+(k-4)=k by omega] at poly
  have sub : t+1≤k+1 := by dsimp [t]; omega
  have right := Nat.le_trans (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 sub)) (Nat.le_trans poly high)
  rw [Nat.mul_assoc] at right
  change (t+1)*(L+k)≤D
  rw [Nat.mul_add]
  omega

end Erdos77CubeLevel

#print axioms Erdos77CubeLevel.scale
#print axioms Erdos77CubeLevel.price
