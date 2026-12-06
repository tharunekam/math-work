import LogTriangle

namespace Rule30TriangleAsymptotic
open Rule30TriangleLog

theorem nat_le_two_pow (n : Nat) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : 0<2^n := by positivity
    rw [Nat.pow_succ]
    omega

theorem burn_estimate (s : Nat) : burnIn s≤2^21*(s+1)*2^(2*s) := by
  let P:=periodLimit s
  have pos : 1≤P := by dsimp [P,periodLimit]; positivity
  have fit : s+1≤(s+1)*P := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (s+1) pos
  have eq : burnIn s=(12*s*P+6*s+9)*P := by dsimp [burnIn,prefixWidth,P]; ring
  have pre : 12*s*P+6*s+9≤27*(s+1)*P := by nlinarith only [fit]
  have p : P=256*2^s := by simp [P,periodLimit,Nat.pow_add,Nat.mul_comm]
  rw [eq,show 2*s=s+s by omega,Nat.pow_add]
  calc
    _ ≤ 27*(s+1)*P*P := Nat.mul_le_mul_right P pre
    _ = (27*256*256)*((s+1)*2^s*2^s) := by rw [p]; ring
    _ ≤ 2^21*((s+1)*2^s*2^s) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem available_budget (k l : Nat) (big : 2^21*(k+1)^2≤l) :
    (k+1)*burnIn (k*l)≤2^(2*(k+1)*l) := by
  have hl : 1≤l := by
    have pos : 0<2^21*(k+1)^2 := by positivity
    omega
  have a : k*l+1≤(k+1)*l := by nlinarith only [hl]
  have b:=Nat.mul_le_mul_left (2^21*(k+1)) a
  have c:=Nat.mul_le_mul_right l big
  have d:=Nat.mul_le_mul (nat_le_two_pow l) (nat_le_two_pow l)
  have factor : 2^21*(k+1)*(k*l+1)≤2^l*2^l := by nlinarith only [b,c,d]
  have cap:=Nat.mul_le_mul_left (k+1) (burn_estimate (k*l))
  have product:=Nat.mul_le_mul_right (2^(2*(k*l))) factor
  rw [show 2*(k+1)*l=l+l+2*(k*l) by ring,Nat.pow_add,Nat.pow_add]
  nlinarith only [cap,product]

/-- A logarithmic dyadic-block consequence of an exact finite population charge.
Each requested relative precision k has a fixed lower cutoff on the block l. -/
theorem dyadic_block (G : Nat → Int)
    (charge : ∀s n,6*(s:Int)*((n-burnIn s:Nat):Int)≤14*G n+202*(n:Int)+175)
    (k l n : Nat) (big : 2^21*(k+1)^2≤l) (starts : 2^(2*(k+1)*l)≤n) :
    6*(k:Int)^2*(l:Int)*(n:Int) ≤ 14*((k:Int)+1)*G n+
      202*((k:Int)+1)*(n:Int)+175*((k:Int)+1) := by
  let h:=burnIn (k*l)
  have cost : (k+1)*h≤n := le_trans (available_budget k l big) starts
  have included : h≤n := by
    have z:=Nat.mul_le_mul_right h (show 1≤k+1 by omega)
    simp only [Nat.one_mul] at z
    omega
  have icost : ((k:Int)+1)*(h:Int)≤(n:Int) := by exact_mod_cast cost
  have lower : (k:Int)*(n:Int)≤((k:Int)+1)*((n-h:Nat):Int) := by
    rw [Int.ofNat_sub included]
    nlinarith only [icost]
  have a:=mul_le_mul_of_nonneg_left lower (show (0:Int)≤6*(k:Int)*(l:Int) by positivity)
  have raw:=charge (k*l) n
  change 6*((k*l:Nat):Int)*((n-h:Nat):Int)≤14*G n+202*(n:Int)+175 at raw
  rw [Int.ofNat_mul] at raw
  have b:=mul_le_mul_of_nonneg_left raw (show (0:Int)≤(k:Int)+1 by positivity)
  nlinarith only [a,b]

end Rule30TriangleAsymptotic
#print axioms Rule30TriangleAsymptotic.burn_estimate
#print axioms Rule30TriangleAsymptotic.available_budget
#print axioms Rule30TriangleAsymptotic.dyadic_block
