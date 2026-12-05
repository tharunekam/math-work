import ErdosSpencerMethodCeiling
import ErdosSpencerArithmetic
import Mathlib.Order.Lattice.Nat

namespace Erdos77SpencerExact

open Filter
open scoped Topology

def feasible (k : ℕ) : Set ℕ :={n | k≤n ∧ 6*closed n k≤2^(k.choose 2)}
noncomputable def cutoff (k : ℕ) :=sSup (feasible k)

private theorem feasible_nonempty {k : ℕ} (hk : 3≤k) : (feasible k).Nonempty :=by
  refine ⟨k,le_refl _,?_⟩
  have d:=Nat.choose_le_choose 2 hk
  have small : 3≤k.choose 2:=by simpa using d
  have zero : k≠0:=by omega
  have pred : k-1≠0:=by omega
  have cl : closed k k=1:=by simp [closed,zero,pred]
  rw [cl]
  calc 6*1 ≤ (2:ℕ)^3 :=by decide
       _ ≤ _ :=Nat.pow_le_pow_right (by decide) small

private theorem feasible_bounded {k : ℕ} (hk : 3≤k) : BddAbove (feasible k) :=by
  let t:=k-2
  let D:=k.choose 2
  refine ⟨2*k+t.factorial*2^D,?_⟩
  intro n hit
  obtain ⟨hn,h⟩:=hit
  change 6*closed n k≤2^D at h
  let A:=n-k+1-t
  have dt : 0<D:=Nat.choose_pos (by omega)
  have s : t≥1:=by dsimp only [t];omega
  have ct : (n-k).choose t≤2^D :=by
    calc
      _ ≤ D*(n-k).choose t :=Nat.le_mul_of_pos_left _ dt
      _ ≤ closed n k :=(closed_sandwich (by omega) hn).1
      _ ≤ _ :=by omega
  have base : A≤A^t :=by
    by_cases z:A=0
    · simp [z]
    · simpa only [pow_one] using Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) s
  have cg : A≤t.factorial*2^D :=by
    calc A ≤ A^t :=base
         _ ≤ (n-k).descFactorial t :=Nat.pow_sub_le_descFactorial _ _
         _ = t.factorial*(n-k).choose t :=Nat.descFactorial_eq_factorial_mul_choose _ _
         _ ≤ _ :=Nat.mul_le_mul_left _ ct
  dsimp only [A,t] at cg
  dsimp only [t]
  omega

theorem cutoff_feasible {k : ℕ} (hk : 3≤k) : cutoff k∈feasible k :=
  Nat.sSup_mem (feasible_nonempty hk) (feasible_bounded hk)

theorem cutoff_maximal {k n : ℕ} (hk : 3≤k) (hit : n∈feasible k) : n≤cutoff k :=
  le_csSup (feasible_bounded hk) hit

private noncomputable def successorCut (k : ℕ) :=max k (cutoff k+1)

private theorem successor_eq {k : ℕ} (hk : 3≤k) : successorCut k=cutoff k+1 :=
  max_eq_right (by have h:=(cutoff_feasible hk).1;omega)

private theorem coarse_fails (k : ℕ) (hk : 3≤k) : ¬Erdos77Spencer.criterion (successorCut k) k :=by
  rw [successor_eq hk]
  intro hit
  let n:=cutoff k+1
  have nk : k≤n:=by have h:=(cutoff_feasible hk).1;dsimp only [n];omega
  have sh:= (closed_sandwich (by omega) nk).2
  have older : closed n k≤k.choose 2*n.choose (k-2)+1 :=by
    refine sh.trans ?_
    unfold pairBound
    have mono:=Nat.choose_le_choose (k-2) (Nat.sub_le n 2)
    exact (Nat.mul_le_mul_left (k.choose 2) mono).trans (Nat.le_succ _)
  have pass : n∈feasible k :=
    ⟨nk,(Nat.mul_le_mul_left 6 older).trans hit⟩
  have bad:=cutoff_maximal hk pass
  dsimp only [n] at bad
  omega

/-- Limit of the optimized sufficient construction size. The sequence is the
integer local-lemma cutoff, rather than the extremal diagonal Ramsey number. -/
theorem cutoff_ratio :
    Tendsto (fun k : ℕ=>Real.exp 1*(cutoff k:ℝ)/((k:ℝ)*(Real.sqrt 2)^(k+1))) atTop (𝓝 1) :=by
  apply tendsto_order.2
  constructor
  · intro a ha
    let b:ℝ:=(1+max a 0)/2
    have a0 : a≤max a 0:=le_max_left _ _
    have zz : 0≤max a 0:=le_max_right _ _
    have small : max a 0<1:=max_lt_iff.2 ⟨ha,by norm_num⟩
    have bp : 0<b:=by dsimp only [b];linarith
    have b1 : b<1:=by dsimp only [b];linarith
    have ab : 0<b-a:=by dsimp only [b];linarith
    have low:=Erdos77Spencer.spencer_eventual successorCut (fun k=>le_max_left _ _) coarse_fails b bp b1
    obtain ⟨N,hN⟩:=exists_nat_gt (Real.exp 1/(b-a))
    filter_upwards [low,eventually_ge_atTop (max N 32)] with k hcut large
    have hi : 32≤k:=(le_max_right _ _).trans large
    have reach : Real.exp 1/(b-a)<(k:ℝ):=
      hN.trans_le (by exact_mod_cast ((le_max_left _ _).trans large))
    rw [successor_eq (by omega)] at hcut
    push_cast at hcut
    let J:=(Real.sqrt 2)^(k+1)
    have r : 1≤Real.sqrt 2:=by
      have sq:=Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have j1 : 1≤J:=one_le_pow₀ r
    have kp : 0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    have big : (k:ℝ)≤(k:ℝ)*J :=by simpa only [mul_one] using mul_le_mul_of_nonneg_left j1 kp.le
    have fixed:= (div_lt_iff₀ ab).1 reach
    have spare : Real.exp 1<((k:ℝ)*J)*(b-a) :=
      fixed.trans_le (mul_le_mul_of_nonneg_right big ab.le)
    change b*(k:ℝ)*J≤Real.exp 1*((cutoff k:ℝ)+1) at hcut
    apply (lt_div_iff₀ (mul_pos kp (lt_of_lt_of_le (by norm_num) j1))).2
    nlinarith only [spare,hcut]
  · intro a ha
    filter_upwards [eventually_ge_atTop 32] with k large
    obtain ⟨nk,h⟩:=cutoff_feasible (by omega : 3≤k)
    have pure : closed (cutoff k) k≤2^(k.choose 2):=by omega
    have up:=sharp_method_ceiling large nk pure
    have kp : 0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    have pos : 0<(k:ℝ)*(Real.sqrt 2)^(k+1):=by positivity
    exact (show Real.exp 1*(cutoff k:ℝ)/((k:ℝ)*(Real.sqrt 2)^(k+1))≤1 from
      (div_le_one pos).2 up).trans_lt ha

theorem cutoff_prefactor :
    Tendsto (fun k : ℕ=>(cutoff k:ℝ)/((k:ℝ)*(Real.sqrt 2)^k))
      atTop (𝓝 (Real.sqrt 2/Real.exp 1)) :=by
  have h : Tendsto (fun k : ℕ=>(Real.sqrt 2/Real.exp 1)*
      (Real.exp 1*(cutoff k:ℝ)/((k:ℝ)*(Real.sqrt 2)^(k+1)))) atTop
      (𝓝 ((Real.sqrt 2/Real.exp 1)*1)) :=tendsto_const_nhds.mul cutoff_ratio
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have kp : 0<(k:ℝ):=by exact_mod_cast hk
  have qp : 0<Real.sqrt 2:=by positivity
  rw [pow_succ]
  field_simp [kp.ne',qp.ne'] <;> ring

end Erdos77SpencerExact

#print axioms Erdos77SpencerExact.cutoff_feasible
#print axioms Erdos77SpencerExact.cutoff_maximal
#print axioms Erdos77SpencerExact.cutoff_ratio
#print axioms Erdos77SpencerExact.cutoff_prefactor
