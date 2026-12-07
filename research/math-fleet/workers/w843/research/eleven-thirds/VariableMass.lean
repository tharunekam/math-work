import FifthShell

namespace Fleet687.Bonferroni

open Finset Nat

private theorem log_of_taylor {u v : ℕ} {t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 0 ≤ t) (estimate : (u:ℝ)/v ≤ ∑ i ∈ range 13, t^i / (i.factorial:ℝ)) :
    Real.log ((u:ℝ)/v) ≤ t := by
  apply (Real.log_le_iff_le_exp (div_pos (by exact_mod_cast hu) (by exact_mod_cast hv))).mpr
  exact estimate.trans (Real.sum_le_exp_of_nonneg ht 13)

private theorem unequal_shell {u v b : ℕ} {t : ℝ} (hv : 0<v) (cutoff : 1048576≤b*v)
    (ht : 0≤t) (estimate : Real.log ((u:ℝ)/v)≤t) :
    (∑ p ∈ (Ioc (2^(b*v)) (2^(b*u))).filter Nat.Prime,(p:ℝ)⁻¹) ≤
       (11112/10000)*t + 2/1048576 := by
  have scale : ((2:ℕ)^(b*u))^v ≤ ((2:ℕ)^(b*v))^u := by
    rw [←pow_mul,←pow_mul,show b*u*v=b*v*u by ring]
  exact fifth_outer_from_log cutoff hv scale ht estimate

theorem unequal_mass_0 (b : ℕ) (cutoff : 1048576 ≤ b*34200) :
    (∑ p ∈ (Ioc (2^(b*34200)) (2^(b*65536))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (1807:ℝ)/2500 := by
  have logr : Real.log ((65536:ℝ)/34200) ≤ (236846479:ℝ)/364118016 := by
    apply log_of_taylor (u:=65536) (v:=34200) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=34200) (u:=65536) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

theorem unequal_mass_1 (b : ℕ) (cutoff : 1048576 ≤ b*17600) :
    (∑ p ∈ (Ioc (2^(b*17600)) (2^(b*34200))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (7383:ℝ)/10000 := by
  have logr : Real.log ((34200:ℝ)/17600) ≤ (241925519:ℝ)/364118016 := by
    apply log_of_taylor (u:=34200) (v:=17600) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=17600) (u:=34200) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

theorem unequal_mass_2 (b : ℕ) (cutoff : 1048576 ≤ b*10100) :
    (∑ p ∈ (Ioc (2^(b*10100)) (2^(b*17600))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (6173:ℝ)/10000 := by
  have logr : Real.log ((17600:ℝ)/10100) ≤ (67425413:ℝ)/121372672 := by
    apply log_of_taylor (u:=17600) (v:=10100) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=10100) (u:=17600) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

theorem unequal_mass_3 (b : ℕ) (cutoff : 1048576 ≤ b*6300) :
    (∑ p ∈ (Ioc (2^(b*6300)) (2^(b*10100))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (2623:ℝ)/5000 := by
  have logr : Real.log ((10100:ℝ)/6300) ≤ (57300101:ℝ)/121372672 := by
    apply log_of_taylor (u:=10100) (v:=6300) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=6300) (u:=10100) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

theorem unequal_mass_4 (b : ℕ) (cutoff : 1048576 ≤ b*2650) :
    (∑ p ∈ (Ioc (2^(b*2650)) (2^(b*6300))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (1203:ℝ)/1250 := by
  have logr : Real.log ((6300:ℝ)/2650) ≤ (315358607:ℝ)/364118016 := by
    apply log_of_taylor (u:=6300) (v:=2650) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=2650) (u:=6300) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

theorem unequal_mass_5 (b : ℕ) (cutoff : 1048576 ≤ b*1250) :
    (∑ p ∈ (Ioc (2^(b*1250)) (2^(b*2650))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (8351:ℝ)/10000 := by
  have logr : Real.log ((2650:ℝ)/1250) ≤ (91214981:ℝ)/121372672 := by
    apply log_of_taylor (u:=2650) (v:=1250) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=1250) (u:=2650) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

theorem unequal_mass_6 (b : ℕ) (cutoff : 1048576 ≤ b*650) :
    (∑ p ∈ (Ioc (2^(b*650)) (2^(b*1250))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (1817:ℝ)/2500 := by
  have logr : Real.log ((1250:ℝ)/650) ≤ (79385733:ℝ)/121372672 := by
    apply log_of_taylor (u:=1250) (v:=650) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=650) (u:=1250) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

theorem unequal_mass_7 (b : ℕ) (cutoff : 1048576 ≤ b*360) :
    (∑ p ∈ (Ioc (2^(b*360)) (2^(b*650))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (6567:ℝ)/10000 := by
  have logr : Real.log ((650:ℝ)/360) ≤ (215186831:ℝ)/364118016 := by
    apply log_of_taylor (u:=650) (v:=360) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=360) (u:=650) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

theorem unequal_mass_8 (b : ℕ) (cutoff : 1048576 ≤ b*140) :
    (∑ p ∈ (Ioc (2^(b*140)) (2^(b*360))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (656:ℝ)/625 := by
  have logr : Real.log ((360:ℝ)/140) ≤ (114644101:ℝ)/121372672 := by
    apply log_of_taylor (u:=360) (v:=140) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=140) (u:=360) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

theorem unequal_mass_9 (b : ℕ) (cutoff : 1048576 ≤ b*64) :
    (∑ p ∈ (Ioc (2^(b*64)) (2^(b*140))).filter Nat.Prime,(p:ℝ)⁻¹) ≤ (87:ℝ)/100 := by
  have logr : Real.log ((140:ℝ)/64) ≤ (285080975:ℝ)/364118016 := by
    apply log_of_taylor (u:=140) (v:=64) (by decide) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact (unequal_shell (v:=64) (u:=140) (by decide) cutoff (by norm_num) logr).trans (by norm_num)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.unequal_mass_0
#print axioms Fleet687.Bonferroni.unequal_mass_1
#print axioms Fleet687.Bonferroni.unequal_mass_2
#print axioms Fleet687.Bonferroni.unequal_mass_3
#print axioms Fleet687.Bonferroni.unequal_mass_4
#print axioms Fleet687.Bonferroni.unequal_mass_5
#print axioms Fleet687.Bonferroni.unequal_mass_6
#print axioms Fleet687.Bonferroni.unequal_mass_7
#print axioms Fleet687.Bonferroni.unequal_mass_8
#print axioms Fleet687.Bonferroni.unequal_mass_9
