import TopLargeCert
import Mathlib.Tactic.IntervalCases

namespace MO121687.TopHinge

private theorem moderate_log_bounds (g : ℕ) (hg : 15≤g) :
    -(15:ℝ)/14 ≤ logMiss g ∧ logMiss g≤-1 := by
  have HG : (15:ℝ)≤g := by exact_mod_cast hg
  have hg' : (0:ℝ)<g := by linarith
  have hgm : (0:ℝ)<g-1 := by linarith
  have hp : (((misses g:ℚ):ℝ))=((g:ℝ)-1)/g := by
    unfold misses hit
    push_cast
    field_simp
  have hp0 : (0:ℝ)<(misses g:ℚ) := by rw [hp]; positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
  have hu := Real.log_le_sub_one_of_pos hp0
  rw [Real.log_inv] at hl
  unfold logMiss
  constructor
  · have H := mul_le_mul_of_nonneg_left hl hg'.le
    have hr : (g:ℝ)*((((misses g:ℚ):ℝ))⁻¹-1) ≤ (15:ℝ)/14 := by
      rw [hp]
      field_simp
      linarith
    linarith only [H,hr]
  · have H := mul_le_mul_of_nonneg_left hu hg'.le
    have hr : (g:ℝ)*(((misses g:ℚ):ℝ)-1) = -1 := by rw [hp]; field_simp; ring
    linarith only [H,hr]

/-- The global mean and merge size enter the first-put argument only through
this rational binomial probability inequality. -/
theorem moderate_first_curve (g n : ℕ) (hg : 15≤g) (hn : 40≤n)
    (hP : (1+2/(n:ℚ))/8 ≤ (misses g)^(2*g)) : FirstCurve g (2-2/(n:ℚ)) := by
  let a := logMiss g
  let c : ℝ := 2-2/(n:ℝ)
  let P : ℝ := ((misses g:ℚ):ℝ)^(2*g)
  obtain ⟨ha,ha'⟩ := moderate_log_bounds g hg
  have HN : (40:ℝ)≤n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  have hsmall : (2:ℝ)/n≤1/20 := by apply (div_le_iff₀ hn').mpr; linarith
  have hc1 : (39:ℝ)/20≤c := by dsimp [c]; linarith
  have hc2 : c≤2 := by dsimp [c]; exact sub_le_self _ (by positivity)
  have hp : (0:ℚ)<misses g := by
    unfold misses hit
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1<g by omega)))
  have hp' : 0<P := pow_pos (by exact_mod_cast hp) _
  have heq : Real.exp (2*a)=P := by
    have hh : 2*a=((2*g:ℕ):ℝ)*Real.log ((misses g:ℚ):ℝ) := by dsimp [a,logMiss]; push_cast; ring
    rw [hh,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hp)]
  have hc : (3-c)^2/8 ≤ Real.exp (a*c) := by
    have hpR : (1+2/(n:ℝ))/8 ≤ P := by
      have h := (Rat.cast_le (K:=ℝ)).mpr hP
      push_cast at h
      exact h
    have hb : 1+2/(n:ℝ) ≤ Real.exp (-(2/(n:ℝ))*a) := by
      have hh := mul_le_mul_of_nonneg_left ha' (show 0≤(2:ℝ)/n by positivity)
      linarith only [Real.add_one_le_exp (-(2/(n:ℝ))*a),hh]
    calc
      _ = ((1+2/(n:ℝ))/8)*(1+2/(n:ℝ)) := by dsimp [c]; ring
      _ ≤ P*Real.exp (-(2/(n:ℝ))*a) :=
        mul_le_mul hpR hb (by positivity) hp'.le
      _ = _ := by rw [←heq,←Real.exp_add]; congr 1; dsimp [c]; ring
  intro T Z hT hZ hW
  let W := 2*T+Z
  have hW0 : c≤W := by push_cast at hW; exact hW
  have hW1 : W≤3 := by dsimp [W]; linarith
  have hc3 : 0<3-c := by linarith
  have hhalf : (3-W)/(3-c) ≤ Real.exp (a*(W-c)/2) := by
    have hinv : (3:ℝ)/4 ≤ 1/(3-c) := (le_div_iff₀ hc3).mpr (by linarith)
    have hsum : 0≤1/(3-c)+a/2 := by dsimp [a]; linarith only [hinv,ha]
    have hh := mul_nonneg (sub_nonneg.mpr hW0) hsum
    calc
      _ = 1-(W-c)*(1/(3-c)) := by field_simp; ring
      _ ≤ _ := by linarith only [hh,Real.add_one_le_exp (a*(W-c)/2)]
  have hs : ((3-W)/(3-c))^2 ≤ Real.exp (a*(W-c)) := by
    have hh := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hW1) hc3.le) hhalf 2
    rw [←Real.exp_nat_mul] at hh
    calc
      _ ≤ _ := hh
      _ = _ := by congr 1; push_cast; ring
  calc
    _ ≤ (3-W)^2/8 := by dsimp [W]; nlinarith only [sq_nonneg (2*(1-T)-(1-Z))]
    _ = ((3-c)^2/8)*(((3-W)/(3-c))^2) := by field_simp
    _ ≤ Real.exp (a*c)*Real.exp (a*(W-c)) :=
      mul_le_mul hc hs (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

theorem moderate_call_bounds (g : ℕ) (hg : 15≤g) : CallBounds g := by
  by_cases h : 40≤g
  · exact call_bounds g h
  have h39 : g≤39 := by omega
  interval_cases g <;> norm_num [CallBounds,callA,callB,misses,hit]

end MO121687.TopHinge

namespace MO121687.Full
open MO121687.TopHinge

/-- Analytic component certificate applicable even in finite-dimensional
ranges when the displayed rational comparison holds. -/
theorem moderate_qZero_cert (k g n s : ℕ) (hn : k+g=n) (hg : 15≤g) (hn40 : 40≤n)
    (hP : (1+2/(n:ℚ))/8 ≤ (misses g)^(2*g))
    (hs : s<n) (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) :=
  qZero_cert_of_curves k g n s hn (by omega) hn40 (2-2/(n:ℚ))
    (moderate_first_curve g n hg hn40 hP) (moderate_call_bounds g hg) le_rfl hs hq

theorem moderate_qZero_nat (k g n s : ℕ) (hn : k+g=n) (hg : 15≤g) (hn40 : 40≤n)
    (hP : (n+2)*g^(2*g)≤8*n*(g-1)^(2*g))
    (hs : s<n) (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  apply moderate_qZero_cert k g n s hn hg hn40 _ hs hq
  have h : ((n:ℚ)+2)*(g:ℚ)^(2*g) ≤ 8*n*((g:ℚ)-1)^(2*g) := by
    have h' := (Nat.cast_le (α:=ℚ)).mpr hP
    push_cast [Nat.cast_sub (show 1≤g by omega)] at h'
    exact h'
  have hm : misses g=((g:ℚ)-1)/g := by unfold misses hit; field_simp
  rw [hm,div_pow]
  field_simp
  linarith only [h]

theorem infinite_moderate_qZero (k g n s : ℕ) (hn : k+g=n) (hg : 15≤g) (hn229 : 229≤n)
    (hs : s<n) (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  apply moderate_qZero_cert k g n s hn hg (by omega) _ hs hq
  have hlow (j : ℕ) : 15≤j → (misses 15)^15≤(misses j)^j := by
    intro hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact ih.trans (misses_self_pow_step j (by omega))
  have hP := pow_le_pow_left₀ (pow_nonneg (misses_nonneg 15 (by decide)) 15) (hlow g hg) 2
  have hN : (229:ℚ)≤n := by exact_mod_cast hn229
  have hy : (2:ℚ)/n≤2/229 := by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
  rw [Nat.mul_comm,pow_mul]
  apply le_trans _ hP
  have hh : ((1:ℚ)+2/229)/8≤((misses 15)^15)^2 := by norm_num [misses,hit]
  linarith

end MO121687.Full

#print axioms MO121687.Full.moderate_qZero_nat
#print axioms MO121687.Full.infinite_moderate_qZero
