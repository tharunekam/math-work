import TopQOne
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.LinearCombination

namespace MO121687.TopHinge

open Finset

/-- The expected loss above level two in L iid Bernoulli trials. -/
def binCall (g L : ℕ) : ℚ :=
  2*misses g^L + (L:ℚ)*hit g*misses g^(L-1) - 2 + (L:ℚ)*hit g

/-- Its forward slope at L. -/
def binSlope (g L : ℕ) : ℚ :=
  hit g * (1-misses g^L - (L:ℚ)*hit g*misses g^(L-1))

theorem putGap_two_eq_call (g u v : ℕ) :
    putGap g (2*u+v) 0 u v 2 = binCall g (2*u+v) - ((u:ℚ)/g)*((v:ℚ)/g) := by
  rw [putGap_two]
  unfold binCall hit
  push_cast
  ring

theorem binCall_succ (g L : ℕ) :
    binCall g (L+1) = binCall g L + binSlope g L := by
  cases L with
  | zero => simp [binCall,binSlope,misses]; ring
  | succ L =>
    simp only [binCall,binSlope,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel, pow_succ, misses]
    ring

theorem binSlope_mono (g : ℕ) (hg : 0<g) : Monotone (binSlope g) := by
  apply monotone_nat_of_le_succ
  intro L
  cases L with
  | zero => simp [binSlope,misses]
  | succ L =>
    have hpos : 0 ≤ ((L:ℚ)+1)*(hit g)^3*(misses g)^L := by
      have h := misses_nonneg _ hg
      have hu : 0 ≤ hit g := by unfold hit; positivity
      positivity
    apply sub_nonneg.mp
    calc
      (0:ℚ) ≤ _ := hpos
      _ = _ := by
        simp only [binSlope,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,misses]
        ring

private theorem seq_tangent (F S : ℕ → ℚ) (hF : ∀ k, F (k+1)=F k+S k)
    (hS : Monotone S) (m k : ℕ) :
    F m + ((k:ℚ)-m)*S m ≤ F k := by
  have hpair (j l : ℕ) :
      F j + (l:ℚ)*S j ≤ F (j+l) ∧ F (j+l) ≤ F j + (l:ℚ)*S (j+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [←Nat.add_assoc, hF]
      push_cast
      constructor
      · linarith only [ih.1, hS (show j ≤ j+l by omega)]
      · have htop := hS (show j+l ≤ j+l+1 by omega)
        have hl := mul_le_mul_of_nonneg_left htop (show 0≤(l:ℚ) by positivity)
        linarith only [ih.2, htop, hl]
  by_cases hm : m≤k
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
    simpa using (hpair m l).1
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show k≤m by omega)
    have H := (hpair k l).2
    push_cast
    linarith only [H]

def callA (g : ℕ) : ℚ := (misses g)^(2*g)*(2+2/(misses g))

def callB (g : ℕ) : ℚ := 1-(misses g)^(2*g)*(1+2/(misses g))

theorem binCall_tangent (g k : ℕ) (hg : 2≤g) :
    callA g + callB g*((k:ℚ)/g-2) ≤ binCall g k := by
  have HG : (1:ℚ)<g := by exact_mod_cast hg
  have hp : misses g≠0 := ne_of_gt (sub_pos.mpr ((div_lt_one (by positivity)).mpr HG))
  have hmem : (misses g)^(2*g-1) = (misses g)^(2*g)/(misses g) := by
    apply (eq_div_iff hp).mpr
    rw [← pow_succ, show 2*g-1+1=2*g by omega]
  have ha : binCall g (2*g)=callA g := by
    unfold binCall callA
    rw [hmem]
    push_cast
    unfold hit
    field_simp
    ring
  have hb : binSlope g (2*g)=callB g/(g:ℚ) := by
    unfold binSlope callB
    rw [hmem]
    push_cast
    unfold hit
    field_simp
    ring
  have H := seq_tangent (binCall g) (binSlope g) (binCall_succ g) (binSlope_mono g (by omega)) (2*g) k
  rw [ha,hb] at H
  push_cast at H
  convert H using 1
  field_simp


/-- The classical monotonicity follows by a single Bernoulli estimate. -/
theorem misses_self_pow_step (g : ℕ) (hg : 2≤g) :
    (misses g)^g ≤ (misses (g+1))^(g+1) := by
  have HG : (1:ℚ)<g := by exact_mod_cast hg
  have hp : 0<misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr HG)
  have hp' : 0<misses (g+1) := by
    unfold misses hit
    push_cast
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hgm : (0:ℚ)<g-1 := by linarith
  let x := 1/(((g:ℚ)-1)*(g+1))
  have hx : 0<x := by dsimp [x]; positivity
  have hb := one_add_mul_le_pow (show (-2:ℚ)≤x by linarith) g
  have hratio : misses g*(1+x)=misses (g+1) := by
    unfold misses hit x
    push_cast
    field_simp
    ring
  have hbase : 1 ≤ (1+(g:ℚ)*x)*misses (g+1) := by
    unfold x misses hit
    push_cast
    field_simp
    linarith
  calc
    _ = (misses g)^g*1 := by ring
    _ ≤ (misses g)^g*((1+(g:ℚ)*x)*misses (g+1)) :=
      mul_le_mul_of_nonneg_left hbase (pow_nonneg hp.le _)
    _ ≤ (misses g)^g*((1+x)^g*misses (g+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hp'.le) (pow_nonneg hp.le _)
    _ = _ := by rw [←mul_assoc,←mul_pow,hratio,pow_succ]

private theorem second_order_bernoulli (x : ℚ) (hx : 0≤x) (n : ℕ) :
    1+(n:ℚ)*x+(n:ℚ)*(n-1)*x^2/2 ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0≤(n:ℚ)*(n-1) := by
      cases n with
      | zero => norm_num
      | succ n =>
        push_cast
        rw [add_sub_cancel_right]
        positivity
    have hC := mul_nonneg hp (pow_nonneg hx 3)
    push_cast
    rw [pow_succ (1+x) n]
    linarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+x by linarith),hC]

theorem misses_self_pow_le (g : ℕ) (hg : 2≤g) : (misses g)^g ≤ 2/5 := by
  have HG : (1:ℚ)<g := by exact_mod_cast hg
  have hp : 0<misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr HG)
  have hgm : (0:ℚ)<g-1 := by linarith
  let x := 1/((g:ℚ)-1)
  have hx : 0<x := by dsimp [x]; positivity
  have ha := second_order_bernoulli x hx.le g
  have hbase : (5:ℚ)/2 ≤ 1+(g:ℚ)*x+g*(g-1)*x^2/2 := by
    unfold x
    field_simp
    linarith
  have hB := le_trans hbase ha
  have hratio : (1+x)*misses g=1 := by
    unfold x misses hit
    field_simp
    ring
  have H := mul_le_mul_of_nonneg_right hB (pow_nonneg hp.le g)
  rw [← mul_pow, hratio,one_pow] at H
  linarith

theorem call_bounds (g : ℕ) (hg : 40≤g) :
    13/25 ≤ callA g ∧ 1/2 ≤ callB g ∧ callB g ≤ 61/100 := by
  have HG : (40:ℚ)≤g := by exact_mod_cast hg
  have hp : 0<misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hlow (k : ℕ) : 40≤k → (misses 40)^40≤(misses k)^k := by
    intro hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (misses_self_pow_step n (by omega))
  have hpow : (13:ℚ)/100 ≤ (misses g)^(2*g) := by
    rw [Nat.mul_comm, pow_mul]
    have h := pow_le_pow_left₀ (pow_nonneg (misses_nonneg 40 (by decide)) 40) (hlow g hg) 2
    exact le_trans (by norm_num [misses,hit] : (13:ℚ)/100 ≤ ((misses 40)^40)^2) h
  have hpow' : (misses g)^(2*g) ≤ (4:ℚ)/25 := by
    rw [Nat.mul_comm,pow_mul]
    exact le_trans (pow_le_pow_left₀ (pow_nonneg hp.le g) (misses_self_pow_le g (by omega)) 2)
      (by norm_num)
  have hrat : (2:ℚ) ≤ 2/(misses g) := by
    apply (le_div_iff₀ hp).mpr
    unfold misses hit
    have : (0:ℚ)≤1/g := by positivity
    linarith
  have hrat' : 2/(misses g) ≤ (80:ℚ)/39 := by
    apply (div_le_iff₀ hp).mpr
    unfold misses hit
    field_simp
    linarith
  unfold callA callB
  constructor
  · linarith only [mul_le_mul hpow (show 4≤2+2/misses g by linarith)
        (by norm_num : (0:ℚ)≤4) (pow_nonneg hp.le (2*g))]
  · constructor
    · linarith only [mul_le_mul hpow' (show 1+2/misses g≤1+(80:ℚ)/39 by linarith)
          (by linarith : 0≤1+2/misses g) (by norm_num : (0:ℚ)≤4/25)]
    · linarith only [mul_le_mul hpow (show 3≤1+2/misses g by linarith)
          (by norm_num : (0:ℚ)≤3) (pow_nonneg hp.le (2*g))]


/-- Weighted covariance on any finite subset of a chain. -/
theorem centered_mono_nonneg {α : Type*} [LinearOrder α] (I : Finset α)
    (w f x : α → ℚ) (t : ℚ) (hw : ∀ i ∈ I, 0≤w i)
    (h1 : ∑ i ∈ I, w i = 1) (ht : ∑ i ∈ I, w i*x i=t)
    (hf : MonotoneOn f (I : Set α)) (hx : MonotoneOn x (I : Set α)) :
    0 ≤ ∑ i ∈ I, w i*f i*(x i-t) := by
  classical
  have hzero : ∑ i ∈ I, w i*(x i-t)=0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,←sum_mul,h1,ht]
    ring
  have sep (a b : α → ℚ) :
      (∑ i ∈ I, ∑ j ∈ I, (w i*a i)*(w j*b j)) =
        (∑ i ∈ I, w i*a i)*(∑ j ∈ I, w j*b j) := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => (mul_sum ..).symm
  have hpair (i j : α) (hi : i∈I) (hj : j∈I) :
      0≤(w i*w j)*((f i-f j)*(x i-x j)) := by
    apply mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hi hj hij))
        (sub_nonpos.mpr (hx hi hj hij))
    · exact mul_nonneg (sub_nonneg.mpr (hf hj hi hji)) (sub_nonneg.mpr (hx hj hi hji))
  have H := sum_nonneg (fun i hi => sum_nonneg (fun j hj => hpair i j hi hj))
  have expand (i j : α) : (w i*w j)*((f i-f j)*(x i-x j)) =
      (w i*(f i*(x i-t)))*(w j*1) - (w i*f i)*(w j*(x j-t)) -
      (w i*(x i-t))*(w j*f j) + (w i*1)*(w j*(f j*(x j-t))) := by ring
  simp_rw [expand,sum_add_distrib,sum_sub_distrib] at H
  rw [sep _ (fun _ => 1),sep _ (fun j => x j-t),sep (fun i => x i-t),
    sep (fun _ => 1)] at H
  simp only [mul_one,hzero,h1,one_mul,mul_zero,zero_mul,sub_zero,←mul_assoc] at H
  linarith only [H]

private theorem strike_two_scalar (A B t z yn : ℚ)
    (hA : 13/25≤A) (hB : 1/2≤B) (hB' : B≤61/100)
    (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn) :
    (t≤B → 0≤A-2*B+2*B*t+(B-t)*z) ∧
      (B≤t → 0≤A-2*B+2*B*t+(B-t)) := by
  constructor
  · intro h
    rw [hz]
    have hprod := mul_le_mul_of_nonneg_right hB' hy
    have hs : yn^2≤(1/40:ℚ)^2 := pow_le_pow_left₀ hy hy' 2
    nlinarith only [sq_nonneg (t-(1-yn)/2), hA, hprod, hy, hy', hs]
  · intro h
    have := mul_nonneg (show 0≤2*B-1 by linarith) (sub_nonneg.mpr h)
    nlinarith only [this, sq_nonneg (B-1/2), hA]

/-- Rational coefficient bounds sufficient for the second put. -/
def CallBounds (g : ℕ) := 13/25 ≤ callA g ∧ 1/2 ≤ callB g ∧ callB g ≤ 61/100

/-- A covariance proof of the second strike on any independent pair of
finite laws with the specified normalized means. Only monotonicity of the
test on the actual support rectangle is used. -/
theorem second_put_of_bounds (g : ℕ) (hg : 2≤g) (hbounds : CallBounds g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i = 1) (hv1 : ∑ j ∈ J, v j = 1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 2 := by
  let X := fun i : ℕ => (i:ℚ)/g
  let A := callA g
  let B := callB g
  obtain ⟨hA,hB,hB'⟩ := hbounds
  have hco := strike_two_scalar A B t z yn hA hB hB' hy hy' hz
  have HG : (0:ℚ)<g := by positivity
  have hXm : Monotone X := fun _ _ hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) HG.le
  have hXu (j : ℕ) (hj : j∈J) : X j≤1 := by
    exact (div_le_one HG).mpr (by exact_mod_cast hJ j hj)
  let F := fun j => ∑ i ∈ I, w i*f i j
  have hF (j : ℕ) (hj : j∈J) : 0≤F j := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi j hj)
  have hFm : MonotoneOn F (J : Set ℕ) := by
    intro j hj k hk hjk
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hfj i hi hj hk hjk) (hw i hi)
  have hrow (j : ℕ) (hj : j∈J) :
      F j*(A-2*B+2*B*t+(B-t)*X j) ≤
        ∑ i ∈ I, w i*f i j*putGap g (2*i+j) 0 i j 2 := by
    have H := centered_mono_nonneg I w (fun i => f i j) X t hw hw1 ht (hfi j hj) (hXm.monotoneOn _)
    have hfac : 0≤2*B-X j := by linarith only [hB,hXu j hj]
    have hl (i : ℕ) :
        (A-2*B+2*B*t+(B-t)*X j)+(2*B-X j)*(X i-t) ≤ putGap g (2*i+j) 0 i j 2 := by
      rw [putGap_two_eq_call]
      have h := binCall_tangent g (2*i+j) (by omega)
      push_cast at h
      dsimp [A,B,X]
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]
    calc
      _ ≤ F j*(A-2*B+2*B*t+(B-t)*X j)+(∑ i ∈ I, w i*f i j*(X i-t))*(2*B-X j) :=
        le_add_of_nonneg_right (mul_nonneg H hfac)
      _ = ∑ i ∈ I, w i*f i j*((A-2*B+2*B*t+(B-t)*X j)+(2*B-X j)*(X i-t)) := by
        dsimp [F]
        rw [sum_mul,sum_mul,←sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hl i) (mul_nonneg (hw i hi) (hf i hi j hj))
  have hsum :
      0≤∑ j ∈ J, v j*F j*(A-2*B+2*B*t+(B-t)*X j) := by
    rcases le_total t B with hh | hh
    · have H := centered_mono_nonneg J v F X z hv hv1 hzm hFm (hXm.monotoneOn _)
      have hs := add_nonneg
        (mul_nonneg (sum_nonneg (fun j hj => mul_nonneg (hv j hj) (hF j hj))) (hco.1 hh))
        (mul_nonneg H (sub_nonneg.mpr hh))
      calc
        (0:ℚ) ≤ _ := hs
        _ = _ := by
          rw [sum_mul,sum_mul,←sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
    · apply sum_nonneg
      intro j hj
      apply mul_nonneg (mul_nonneg (hv j hj) (hF j hj))
      have h := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (hXu j hj))
      linarith only [h,hco.2 hh]
  exact hsum.trans (sum_le_sum fun j hj => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow j hj) (hv j hj))

theorem large_second_put (g : ℕ) (hg : 40≤g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i = 1) (hv1 : ∑ j ∈ J, v j = 1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 2 :=
  second_put_of_bounds g (by omega) (call_bounds g hg) I J w v t z yn hy hy' hz hw hv
    hw1 hv1 ht hzm hJ f hf hfi hfj

end MO121687.TopHinge

#print axioms MO121687.TopHinge.binCall_tangent
#print axioms MO121687.TopHinge.large_second_put
