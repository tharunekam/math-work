import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed

namespace Erdos77Spencer

open Filter
open scoped Topology

/-- Conservative integer form of Spencer's 1977 local-lemma criterion
since twice exp(1) is smaller than six. -/
def criterion (n k : ℕ) : Prop :=
  6*(k.choose 2*n.choose (k-2)+1)≤2^(k.choose 2)

/-- The falling-factorial form takes k−2 multiplications even for
numerals n with many decimal digits. -/
def testValue (n k : ℕ) :=6*(k.choose 2*n.descFactorial (k-2)+(k-2).factorial)

def testThreshold (k : ℕ) :=(k-2).factorial*2^(k.choose 2)

theorem criterion_iff_falling (n k : ℕ) : criterion n k↔testValue n k≤testThreshold k :=by
  have eq : testValue n k=(k-2).factorial*(6*(k.choose 2*n.choose (k-2)+1)) :=by
    unfold testValue
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    ring
  unfold criterion testThreshold
  rw [eq]
  constructor
  · exact Nat.mul_le_mul_left _
  · exact fun h=>Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)

theorem cutoff_of_neighbor (n k : ℕ) (passes : testValue n k≤testThreshold k)
    (next : testThreshold k<testValue (n+1) k) :
    criterion n k ∧ ∀m,criterion m k→m≤n :=by
  refine ⟨(criterion_iff_falling n k).2 passes,?_⟩
  intro m hit
  by_contra! larger
  have mono:=Nat.choose_le_choose (k-2) (show n+1≤m from larger)
  have h : criterion (n+1) k :=by
    unfold criterion at hit ⊢
    exact (Nat.mul_le_mul_left 6 (Nat.add_le_add_right (Nat.mul_le_mul_left _ mono) 1)).trans hit
  exact (Nat.not_lt_of_ge ((criterion_iff_falling (n+1) k).1 h)) next

private theorem exponent (k : ℕ) (two : 2≤k) :
    (2:ℝ)^(k.choose 2)=2*((Real.sqrt 2)^(k+1))^(k-2) :=by
  let t:=k-2
  have ksplit : k=t+2:=by dsimp only [t];omega
  have pairs : 2*k.choose 2=k*(k-1):=by
    rw [Nat.choose_two_right,Nat.mul_comm 2 _,Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd]
  have poly : (k+1)*t+2=2*k.choose 2 :=by
    rw [pairs,ksplit,show t+2-1=t+1 by omega]
    ring
  let q:=Real.sqrt 2
  have sq : q^2=2 :=Real.sq_sqrt (by norm_num)
  calc
    (2:ℝ)^(k.choose 2)=(q^2)^(k.choose 2) := by rw [sq]
    _ = q^((k+1)*t+2) := by rw [poly,pow_mul]
    _ = 2*(q^(k+1))^t := by rw [pow_add,pow_mul,sq,mul_comm]

/-- Failure of the finite local-lemma criterion forces the sharp
square-root-two/e prefactor up to a polynomial factor under a
(k−2)-th root. This is pure arithmetic and accepts any threshold. -/
theorem spencer_power (n k : ℕ) (big : 3≤k) (nk : k≤n) (fail : ¬criterion n k) :
    (((k-2:ℕ):ℝ)*(Real.sqrt 2)^(k+1))^(k-2)≤
        6*(k.choose 2:ℝ)*(Real.exp 1*(n:ℝ))^(k-2) :=by
  let t:=k-2
  let D:=k.choose 2
  have dp : 0<D:=Nat.choose_pos (by omega)
  have cp : 0<n.choose t:=Nat.choose_pos (by dsimp [t];omega)
  have prodpos : 0<D*n.choose t:=Nat.mul_pos dp cp
  have count : 2^D≤12*(D*n.choose t) :=by
    change ¬6*(D*n.choose t+1)≤2^D at fail
    omega
  have factorial : t.factorial*2^D≤12*D*n^t :=by
    calc
      _ ≤ t.factorial*(12*(D*n.choose t)) := Nat.mul_le_mul_left _ count
      _ = 12*D*n.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hcast : (t.factorial:ℝ)*(2:ℝ)^D≤12*(D:ℝ)*(n:ℝ)^t :=by exact_mod_cast factorial
  have hfact : (t:ℝ)^t≤(Real.exp 1)^t*(t.factorial:ℝ) :=by
    have a:=Real.pow_div_factorial_le_exp (t:ℝ) (Nat.cast_nonneg t) t
    have b:=(div_le_iff₀ (by exact_mod_cast Nat.factorial_pos t : (0:ℝ)<t.factorial)).mp a
    simpa only [show Real.exp (t:ℝ)=(Real.exp 1)^t by simpa only [mul_one] using Real.exp_nat_mul 1 t] using b
  have combined : (t:ℝ)^t*(2:ℝ)^D≤12*(D:ℝ)*(Real.exp 1*(n:ℝ))^t :=by
    calc
      _ ≤ ((Real.exp 1)^t*t.factorial)*2^D :=mul_le_mul_of_nonneg_right hfact (by positivity)
      _ = (Real.exp 1)^t*((t.factorial:ℝ)*2^D) :=mul_assoc _ _ _
      _ ≤ (Real.exp 1)^t*(12*(D:ℝ)*(n:ℝ)^t) :=mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = _ :=by rw [mul_pow];ring
  have exp : (2:ℝ)^D=2*((Real.sqrt 2)^(k+1))^t:=exponent k (by omega)
  rw [exp] at combined
  change ((t:ℝ)*(Real.sqrt 2)^(k+1))^t≤6*(D:ℝ)*(Real.exp 1*(n:ℝ))^t
  rw [mul_pow]
  nlinarith only [combined]

/-- The best classical exponential base obtained by the local lemma
is still sqrt(2); the linear prefactor is sqrt(2)/e. This theorem
exhibits the exact analytic implication of the finite Spencer criterion. -/
theorem spencer_eventual (R : ℕ→ℕ) (size : ∀k,k≤R k)
    (cut : ∀k,3≤k→¬criterion (R k) k) (c : ℝ) (lo : 0<c) (hi : c<1) :
    ∀ᶠ k : ℕ in atTop,c*(k:ℝ)*(Real.sqrt 2)^(k+1)≤Real.exp 1*(R k:ℝ) :=by
  let b:ℝ:=(1+c)/2
  have bp : 0<b:=by dsimp only [b];linarith
  have below : b<1:=by dsimp only [b];linarith
  have gap : 0<b-c:=by dsimp only [b];linarith
  have tiny : ∀ᶠ k : ℕ in atTop,(k:ℝ)^2*b^k<b^2/6 :=
    (tendsto_pow_const_mul_const_pow_of_lt_one 2 bp.le below).eventually
      (eventually_lt_nhds (by positivity))
  obtain ⟨N,tail⟩:=exists_nat_gt (2*b/(b-c))
  filter_upwards [tiny,eventually_ge_atTop (max N 3)] with k small large
  have kmin:3≤k:=(le_max_right _ _).trans large
  have kN:(N:ℝ)≤k:=by exact_mod_cast ((le_max_left _ _).trans large)
  let t:=k-2
  let J:=(Real.sqrt 2)^(k+1)
  let B:=Real.exp 1*(R k:ℝ)
  let D:=k.choose 2
  have tk : t+2=k:=by dsimp only [t];omega
  have tpos : 0<t:=by dsimp only [t];omega
  have tRpos : 0<(t:ℝ):=by exact_mod_cast tpos
  have Jpos:0<J:=by dsimp only [J];positivity
  have tcast : (t:ℝ)+2=k:=by exact_mod_cast tk
  have base : c*(k:ℝ)≤b*(t:ℝ) :=by
    have z:2*b≤(k:ℝ)*(b-c):=(div_le_iff₀ gap).mp (tail.le.trans kN)
    rw [←tcast] at z ⊢
    linarith
  have words : (D:ℝ)≤(k:ℝ)^2 :=by exact_mod_cast Nat.choose_le_pow k 2
  have power : b^k=b^t*b^2:=by rw [←pow_add,tk]
  have weight : 6*(D:ℝ)*b^t<1 :=by
    rw [power] at small
    have scale : 6*(k:ℝ)^2*b^t<1 :=by
      by_contra! bad
      have force:=mul_le_mul_of_nonneg_right bad (sq_nonneg b)
      nlinarith only [small,force]
    have h:=mul_le_mul_of_nonneg_right words (pow_pos bp t).le
    linarith
  have finite : ((t:ℝ)*J)^t≤6*(D:ℝ)*B^t:=spencer_power (R k) k kmin (size k) (cut k kmin)
  have improved : b*((t:ℝ)*J)≤B :=by
    by_contra! fail
    have pow := pow_le_pow_left₀ (by dsimp only [B];positivity) fail.le t
    have wrong : 6*(D:ℝ)*B^t<((t:ℝ)*J)^t :=by
      calc
        _ ≤ 6*(D:ℝ)*(b*((t:ℝ)*J))^t := mul_le_mul_of_nonneg_left pow (by positivity)
        _ = (6*(D:ℝ)*b^t)*((t:ℝ)*J)^t :=by rw [mul_pow];ring
        _ < 1*((t:ℝ)*J)^t :=mul_lt_mul_of_pos_right weight (pow_pos (mul_pos tRpos Jpos) _)
        _ = _ :=one_mul _
    exact (not_lt_of_ge finite) wrong
  exact (mul_le_mul_of_nonneg_right base Jpos.le).trans (by simpa only [mul_assoc] using improved)

end Erdos77Spencer

#print axioms Erdos77Spencer.criterion_iff_falling
#print axioms Erdos77Spencer.cutoff_of_neighbor
#print axioms Erdos77Spencer.spencer_power
#print axioms Erdos77Spencer.spencer_eventual
