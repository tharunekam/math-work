import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

namespace Erdos77CellRules

/-- The full nonexponential loss is absorbed within one bit for every
block of 4200 clique indices beyond the stated explicit starting point. -/
theorem polynomial_absorbed {k : ℕ} (big : 2^40≤k) : (k+100)^1765≤2^(k/4200) :=by
  let z:=Nat.log 2 k
  have zbig : 40≤z:=Nat.le_log_of_pow_le (by decide) big
  have step : ∀n : ℕ,40≤n→4200*1765*(n+2)≤2^n :=by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have low : 2^z≤k:=Nat.pow_log_le_self _ (by omega)
  have high : k<2^(z+1):=Nat.lt_pow_succ_log_self (by decide) k
  have base : k+100≤2^(z+2):=by
    rw [show z+2=z+1+1 by omega,pow_succ]
    omega
  have exponent : (z+2)*1765≤k/4200:=by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    calc
      (z+2)*1765*4200=4200*1765*(z+2):=by ring
      _ ≤ k:=(step z zbig).trans low
  calc
    (k+100)^1765 ≤ (2^(z+2))^1765 :=Nat.pow_le_pow_left base _
    _ = 2^((z+2)*1765) :=(pow_mul _ _ _).symm
    _ ≤ 2^(k/4200) :=Nat.pow_le_pow_right (by decide) exponent

/-- An all-integer exponential certificate. The seed lower bound needed
when applying this to Ramsey graphs is only 2^floor((k−6)/2). -/
theorem cell_exponential_certificate {k q : ℕ} (big : 2^40≤k) (few : q≤2^(k/200)) :
    let s:=(k+20)/21
    let A:=(k+40).choose 41
    (4*q)^43*(A.choose 42)*(60^s+41*s+A+84)≤2^((k-6)/2) :=by
  let s:=(k+20)/21
  let A:=(k+40).choose 41
  let P:=k+100
  let m:=k/4200
  change (4*q)^43*(A.choose 42)*(60^s+41*s+A+84)≤2^((k-6)/2)
  have pp : 100≤P:=by dsimp [P];omega
  have ppos : 0<P:=by omega
  have sp : s≤k:=by dsimp [s];omega
  have ab : A≤P^41:=(Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by dsimp [P];omega) _)
  have pc : A.choose 42≤P^1722:=by
    calc
      A.choose 42 ≤ A^42 := Nat.choose_le_pow _ _
      _ ≤ (P^41)^42 :=Nat.pow_le_pow_left ab _
      _ = P^1722 :=(pow_mul P 41 42).symm
  have extra : 41*s+85≤P^2:=by
    have z:=Nat.mul_le_mul_right P pp
    dsimp only [P] at z ⊢
    nlinarith only [sp,z]
  have sq : P^2≤P^41:=Nat.pow_le_pow_right ppos (by decide)
  have two : 2*P^41≤P^42:=by
    calc
      2*P^41≤P*P^41:=Nat.mul_le_mul_right (P^41) ((by decide : 2≤100).trans pp)
      _ = P^41*P:=Nat.mul_comm _ _
      _ = P^42:=(pow_succ P 41).symm
  have additive : 1+41*s+A+84≤P^43:=by
    calc
      1+41*s+A+84=(41*s+85)+A:=by ring
      _ ≤ P^41+P^41:=Nat.add_le_add (extra.trans sq) ab
      _ = 2*P^41:=(two_mul _).symm
      _ ≤ P^42:=two
      _ ≤ P^43:=Nat.pow_le_pow_right ppos (by decide)
  have spos : 0<(60:ℕ)^s:=Nat.pow_pos (by decide)
  have allF : 60^s+41*s+A+84≤60^s*P^43:=by
    have h:=Nat.mul_le_mul_right (41*s+A+84) (show 1≤(60:ℕ)^s from spos)
    have u:=Nat.mul_le_mul_left ((60:ℕ)^s) additive
    nlinarith only [h,u]
  have cap : (4*q)^43*(A.choose 42)*(60^s+41*s+A+84)≤(4*q)^43*60^s*P^1765:=by
    calc
      _ ≤ (4*q)^43*P^1722*(60^s*P^43) :=Nat.mul_le_mul (Nat.mul_le_mul_left _ pc) allF
      _ = (4*q)^43*60^s*(P^1722*P^43) :=mul_mul_mul_comm _ _ _ _
      _ = _ :=congrArg (fun z : ℕ => (4*q)^43*60^s*z) (pow_add P 1722 43).symm
  have qu : q≤2^(21*(m+1)):=few.trans (Nat.pow_le_pow_right (by decide) (by dsimp [m];omega))
  have su : 60^s≤60^(200*(m+1)):=Nat.pow_le_pow_right (by decide) (by dsimp [s,m];omega)
  have packet : ((4:ℕ)*2^(21*(m+1)))^43*60^(200*(m+1))=
      2^86*(2^903*60^200)^(m+1) :=by
    have qpow : ((2:ℕ)^(21*(m+1)))^43=(2^903)^(m+1) := calc
      _ = 2^(21*(m+1)*43) := (pow_mul 2 _ _).symm
      _ = 2^(903*(m+1)) := congrArg (fun j : ℕ => (2:ℕ)^j) (by omega)
      _ = _ := pow_mul 2 903 (m+1)
    have spow : (60:ℕ)^(200*(m+1))=(60^200)^(m+1) := pow_mul 60 200 (m+1)
    calc
      _ = ((4:ℕ)^43*((2:ℕ)^(21*(m+1)))^43)*60^(200*(m+1)) :=
        congrArg (fun z : ℕ => z*60^(200*(m+1))) (mul_pow 4 _ 43)
      _ = 2^86*((2^903)^(m+1)*(60^200)^(m+1)) := by
        rw [show (4:ℕ)^43=2^86 by decide,qpow,spow,mul_assoc]
      _ = _ := congrArg (fun z : ℕ => 2^86*z) (mul_pow (2^903) (60^200) (m+1)).symm
  have rate : (2:ℕ)^903*60^200≤2^2086:=by decide
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 qu) 43) su
  rw [packet] at h
  have exp : (4*q)^43*60^s≤2^(86+2086*(m+1)):=by
    calc
      _ ≤ 2^86*(2^903*60^200)^(m+1) :=h
      _ ≤ 2^86*(2^2086)^(m+1) :=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rate _)
      _ = _ := (congrArg (fun z : ℕ => 2^86*z) (pow_mul 2 2086 (m+1)).symm).trans
        (pow_add 2 86 (2086*(m+1))).symm
  have poly : P^1765≤2^m:=polynomial_absorbed big
  have block : 86+2086*(m+1)+m≤(k-6)/2:=by dsimp [m];omega
  calc
    _ ≤ (4*q)^43*60^s*P^1765 :=cap
    _ ≤ 2^(86+2086*(m+1))*2^m :=Nat.mul_le_mul exp poly
    _ = 2^(86+2086*(m+1)+m) :=(pow_add _ _ _).symm
    _ ≤ _ :=Nat.pow_le_pow_right (by decide) block

end Erdos77CellRules

#print axioms Erdos77CellRules.polynomial_absorbed
#print axioms Erdos77CellRules.cell_exponential_certificate
