import ErdosSpencerExactGap
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace Erdos77SpencerExact

private theorem factorial_upper {t : ℕ} (ht : 0<t) :
    (t.factorial:ℝ)≤6*(t:ℝ)*((t:ℝ)/Real.exp 1)^t :=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ht.ne'
  let x:ℝ:=(r+1:ℕ)
  have xp : 1≤x:=by dsimp only [x];exact_mod_cast (Nat.succ_le_succ (Nat.zero_le r))
  have ratio : Stirling.stirlingSeq (r+1)≤Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le r)
  have root2 : 1≤Real.sqrt 2 :=by
    have :=Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have e3 : Real.exp 1/Real.sqrt 2≤3 :=by
    apply (div_le_iff₀ (by positivity)).2
    linarith [Real.exp_one_lt_three]
  rw [Stirling.stirlingSeq_one] at ratio
  have q:=ratio.trans e3
  unfold Stirling.stirlingSeq at q
  change ((r+1).factorial:ℝ)/(Real.sqrt (2*x)*(x/Real.exp 1)^(r+1))≤3 at q
  have xp' : 0<x:=by linarith
  have cap:=(div_le_iff₀ (by positivity)).mp q
  have root : Real.sqrt (2*x)≤2*x :=by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [sq_nonneg (x-1)]
  change ((r+1).factorial:ℝ)≤6*x*(x/Real.exp 1)^(r+1)
  refine cap.trans ?_
  have h:=mul_le_mul_of_nonneg_right root (show 0≤(x/Real.exp 1)^(r+1) by positivity)
  linarith

private theorem edge_power (k : ℕ) (hk : 2≤k) :
    (2:ℝ)^(k.choose 2)=2*((Real.sqrt 2)^(k+1))^(k-2) :=by
  let t:=k-2
  have eq : k=t+2:=by dsimp only [t];omega
  have pairs : 2*k.choose 2=k*(k-1) :=by
    rw [Nat.choose_two_right,Nat.mul_comm 2 _,Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd]
  have poly : (k+1)*t+2=2*k.choose 2 :=by
    rw [pairs,eq,show t+2-1=t+1 by omega]
    ring
  let q:=Real.sqrt 2
  have sq : q^2=2:=Real.sq_sqrt (by norm_num)
  calc
    (2:ℝ)^(k.choose 2)=(q^2)^(k.choose 2) :=by rw [sq]
    _=q^((k+1)*t+2) :=by rw [poly,pow_mul]
    _=2*(q^(k+1))^t :=by rw [pow_add,pow_mul,sq,mul_comm]

/-- A finite ceiling on what the exact uniform dependency criterion
can certify. The hypothesis even drops the factor 2 exp(1).
Together with Spencer's lower construction it fixes the asymptotic
linear prefactor for this method, including after exact degree refinement. -/
theorem method_ceiling {n k : ℕ} (hk : 32≤k) (hn : k≤n)
    (test : closed n k≤2^(k.choose 2)) :
    (n:ℝ)≤2*(k:ℝ)+((k-2:ℕ):ℝ)/Real.exp 1*(Real.sqrt 2)^(k+1) :=by
  let D:=k.choose 2
  let t:=k-2
  let A:=n-k+1-t
  let J:=(Real.sqrt 2)^(k+1)
  have tpos : 0<t:=by dsimp only [t];omega
  have dp : 0<D:=Nat.choose_pos (by omega)
  have count : D*(n-k).choose t≤2^D :=(closed_sandwich (by omega) hn).1.trans test
  have small : D*A^t≤t.factorial*2^D :=by
    calc
      _ ≤ D*(n-k).descFactorial t :=Nat.mul_le_mul_left D (Nat.pow_sub_le_descFactorial _ _)
      _ = t.factorial*(D*(n-k).choose t) :=by rw [Nat.descFactorial_eq_factorial_mul_choose];ring
      _ ≤ _ :=Nat.mul_le_mul_left _ count
  have cc : (D:ℝ)*(A:ℝ)^t≤(t.factorial:ℝ)*(2:ℝ)^D:=by exact_mod_cast small
  have dd : 12*t≤D:=by
    dsimp only [D,t]
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide)]
    have c:=Nat.mul_le_mul_left k (show 24≤k-1 by omega)
    nlinarith [Nat.sub_le k 2]
  have dc : 12*(t:ℝ)≤(D:ℝ):=by exact_mod_cast dd
  have ep : (2:ℝ)^D=2*J^t:=edge_power k (by omega)
  have posD : (0:ℝ)<D:=by exact_mod_cast dp
  have posJ : 0<J:=by dsimp only [J];positivity
  have powcap : (D:ℝ)*(A:ℝ)^t≤(D:ℝ)*(((t:ℝ)/Real.exp 1)*J)^t :=by
    calc
      _ ≤ (t.factorial:ℝ)*(2:ℝ)^D :=cc
      _ ≤ (6*(t:ℝ)*((t:ℝ)/Real.exp 1)^t)*(2*J^t) :=by
        rw [←ep]
        exact mul_le_mul_of_nonneg_right (factorial_upper tpos) (by positivity)
      _ = (12*(t:ℝ))*(((t:ℝ)/Real.exp 1)*J)^t :=by rw [mul_pow];ring
      _ ≤ _ :=mul_le_mul_of_nonneg_right dc (by positivity)
  have ac : (A:ℝ)≤((t:ℝ)/Real.exp 1)*J :=by
    by_contra! bad
    have strict:=pow_lt_pow_left₀ bad (by positivity) tpos.ne'
    exact (not_lt_of_ge powcap) (mul_lt_mul_of_pos_left strict posD)
  have raw : n≤2*k+A:=by dsimp only [A,t];omega
  have cast : (n:ℝ)≤2*(k:ℝ)+(A:ℝ):=by exact_mod_cast raw
  change (n:ℝ)≤2*(k:ℝ)+((t:ℝ)/Real.exp 1)*J
  linarith

/-- The prefactor √2/e is also a uniform upper ceiling for the
certificate range, even when its probability multiplier is weakened to 1. -/
theorem sharp_method_ceiling {n k : ℕ} (hk : 32≤k) (hn : k≤n)
    (test : closed n k≤2^(k.choose 2)) :
    Real.exp 1*(n:ℝ)≤(k:ℝ)*(Real.sqrt 2)^(k+1) :=by
  let J:=(Real.sqrt 2)^(k+1)
  have r : 1≤Real.sqrt 2:=by
    have sq:=Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have kR : (32:ℝ)≤k:=by exact_mod_cast hk
  have wide : 3*(k:ℝ)≤J :=by
    calc
      _ ≤ (k:ℝ)^2 :=by nlinarith [sq_nonneg ((k:ℝ)-2)]
      _ ≤ (2:ℝ)^((k-1)/2 : ℕ) :=by exact_mod_cast square_le_half_power k hk
      _ = (Real.sqrt 2)^(2*((k-1)/2)) :=by rw [pow_mul,Real.sq_sqrt (by norm_num)]
      _ ≤ J :=pow_le_pow_right₀ r (by omega)
  have e :=Real.exp_pos (1:ℝ)
  have ke : (k:ℝ)*Real.exp 1≤J :=by
    have u:=mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg k : (0:ℝ)≤k)
    linarith
  let t:=k-2
  have tk : (t:ℝ)+2=k:=by exact_mod_cast (show t+2=k by dsimp only [t];omega)
  have raw :=method_ceiling hk hn test
  change (n:ℝ)≤2*(k:ℝ)+(t:ℝ)/Real.exp 1*J at raw
  calc
    _ ≤ Real.exp 1*(2*(k:ℝ)+(t:ℝ)/Real.exp 1*J) :=mul_le_mul_of_nonneg_left raw e.le
    _ = 2*((k:ℝ)*Real.exp 1)+(t:ℝ)*J :=by field_simp;ring
    _ ≤ (k:ℝ)*J :=by
      calc
        _ ≤ 2*J+(t:ℝ)*J :=by linarith [ke]
        _ = ((t:ℝ)+2)*J :=by ring
        _ = _ :=by rw [tk]

end Erdos77SpencerExact

#print axioms Erdos77SpencerExact.method_ceiling
#print axioms Erdos77SpencerExact.sharp_method_ceiling
