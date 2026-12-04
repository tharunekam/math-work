namespace OMA.W35

open Finset

theorem w35_seed_ratio {U B g : ℕ} {A : Finset ℕ}
    (hp : ∀ p ∈ A, p.Prime ∧ p ≠ 2)
    (h : U * ∏ p ∈ A, (p+1) = 2^B * 5^g * ∏ p ∈ A, p) :
    (U:ℚ) * HargraveGap.rho A = 2^B*5^g := by
  have hden : 0 < ∏ p ∈ A, (p:ℚ) := Finset.prod_pos fun p hpA => by
    exact_mod_cast (hp p hpA).1.pos
  have hcast : (U:ℚ) * ∏ p ∈ A, ((p:ℚ)+1) = 2^B*5^g * ∏ p ∈ A, (p:ℚ) := by
    exact_mod_cast h
  have hquot : HargraveGap.rho A = (∏ p ∈ A, ((p:ℚ)+1))/(∏ p ∈ A, (p:ℚ)) := by
    rw [HargraveGap.rho, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl ?_
    intro p hpA
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (hp p hpA).1.ne_zero
    field_simp
  rw [hquot, ← mul_div_assoc]
  exact (div_eq_iff hden.ne').2 hcast

theorem w35_rho_one_le (A : Finset ℕ) : 1 ≤ HargraveGap.rho A := by
  calc (1:ℚ) = ∏ _p ∈ A, (1:ℚ) := by simp
       _ ≤ HargraveGap.rho A := Finset.prod_le_prod (fun _ _ => zero_le_one)
         (fun p _ => le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ)))

theorem w35_seed_ratios_joint {U V r s : ℚ} {B C m g h : ℕ}
    (hU : U*r=(2:ℚ)^B*5^g) (hV : V*s=(2:ℚ)^C*5^h)
    (hUV : U*V=2^m+1) (hBC : B+C+6=m) (hgh : g+h=3) :
    ((2:ℚ)^m+1)*r*s=125*2^m/64 := by
  have h2 : (2:ℚ)^m=2^(B+C)*64 := by rw [← hBC, pow_add]; norm_num
  calc ((2:ℚ)^m+1)*r*s = (U*r)*(V*s) := by rw [← hUV]; ring
       _ = 2^(B+C)*(5:ℚ)^(g+h) := by rw [hU, hV, pow_add, pow_add]; ring
       _ = 125*(2:ℚ)^m/64 := by rw [hgh, h2]; ring

theorem w35_common_forest_forbidden {d m : ℕ} {P : Finset ℕ}
    (hd : 40 ≤ d) (hm : 2*d ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2^m+1)*(1+5^4)*∏ p ∈ P, (p+1) = 2^(m+1)*5^4*∏ p ∈ P, p)
    (hUV : 2^d+1 ∣ 2^m+1) (h5U : 5 ∣ 2^d+1)
    (hE1 : ¬ Nat.Prime (2^(d+1)-1)) (hE2 : ¬ Nat.Prime (2^(d+2)-1)) : False := by
  classical
  obtain ⟨V, hV⟩ := hUV
  have hVp : 0 < V := by
    by_contra h
    have hz : V=0 := by omega
    rw [hz, mul_zero] at hV
    omega
  obtain ⟨A,R,B,C,g,h,_,_,_,_,_,_,ha,hr,_,_,hBC,hgh,hg1,hg3,hAF,hRF,haD,hrD⟩ :=
    Forest7321.three_seed_partition (m:=m) (U:=2^d+1) (V:=V) (P:=P)
      (by positivity) hVp hV.symm h5U hP hP5 E
  have hAP : ∀ p ∈ A, p.Prime ∧ p ≠ 2 := fun p hp => hP p (ha hp)
  have hRP : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hr hp)
  have h5A : 5 ∉ A := fun hh => hP5 (ha hh)
  have h5R : 5 ∉ R := fun hh => hP5 (hr hh)
  have hf := w35_seed_ratio hAP hAF
  push_cast at hf
  have hs := w35_seed_ratio hRP hRF
  have hUVq : ((2:ℚ)^d+1)*(V:ℚ)=2^m+1 := by exact_mod_cast hV.symm
  have hall := w35_seed_ratios_joint hf hs hUVq hBC hgh
  have hA1 := w35_rho_one_le A
  have hR1 := w35_rho_one_le R
  have hM : (0:ℚ) < 2^m := by positivity
  have hA2 : HargraveGap.rho A ≤ 125/64 := by
    by_contra hh
    have hh' : (125/64:ℚ) < HargraveGap.rho A := lt_of_not_ge hh
    have hpos : 0 < (2:ℚ)^m+1 := by positivity
    have hc := mul_lt_mul_of_pos_left hh' hpos
    have hmul := mul_le_mul_of_nonneg_left hR1
      (mul_nonneg hpos.le (by linarith : 0 ≤ HargraveGap.rho A))
    nlinarith only [hc, hmul, hall]
  have hb := w35_forest_budget_index (by omega : 2 ≤ d) hg1 hg3 hA1 hA2 hf
  have hdq : (2:ℚ)^40 ≤ 2^d := pow_le_pow_right₀ (by norm_num) hd
  rcases (by omega : g=1 ∨ g=2 ∨ g=3) with hg | hg | hg
  · subst g
    apply w35_gamma1_gap hAP h5A (b:=B) (by simpa using haD) hdq
    exact w35_forest_ratio_one (by omega : B+2=d) (by simpa using hf)
  · have hs' := (w35_forest_complement_ratios (Or.inl hg) hb hM hf hall).1 hg
    have hh : h=1 := by omega
    apply w35_gamma2_gap hRP h5R (b:=C) (by simpa [hh] using hrD) hdq
      (pow_lt_pow_right₀ (by norm_num) (by omega : d<m))
    exact hs'
  · have hs' := (w35_forest_complement_ratios (Or.inr hg) hb hM hf hall).2 hg
    have hh : h=0 := by omega
    have hu := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 4) E).2.2.1
    apply w35_gamma3_tail_gap (d:=d) (m:=m) (C:=C) (by omega) hm hRP
      (by simpa [hh] using hrD) _ hE1 hE2 hs'
    intro c hc p hp q hq hcp hcq
    apply hu c (hRP c hc).1 (hRP c hc).2 _ p (hr hp) q (hr hq) hcp hcq
    simpa only [Finset.mem_singleton] using (fun e : c=5 => h5R (e ▸ hc))

end OMA.W35
