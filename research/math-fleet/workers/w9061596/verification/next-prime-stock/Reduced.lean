import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

-- Credit: @tharunekam
-- The ternary search and its soundness theorem come from the registered K4Split ancestor.
-- At the 1471/1531 prefix, a 49-bit frontier check leaves precisely two possible cutoffs.

open Finset
open scoped BigOperators
namespace Prefix1471Next

open private SharpCheck.Inv SharpCheck.cfgOf SharpCheck.CutOK SharpCheck.run SharpCheck.tablesOf
  BalanceProfile.sharpCfg FastSharp.runOf TernarySupport.tops TernarySupport.weight from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private def children : List (ℕ × ℕ × List ℕ × ℕ × ℕ) := [
  (31304672683215264279429120, 19556379051666710238586865, [2063,1531,1471,127,73,31], 2063, 5),
  (46441331277134272879656960, 29017002557998933611398155, [3061,1471,127,73,43,31], 3061, 4)]


private abbrev Ground (b : ℕ) (fr : List (ℕ × ℕ × List ℕ × ℕ × ℕ)) :=
  FastSharp.runOf 12 8 b (SharpCheck.tablesOf 8 b) fr 15166992579077162926080
    9479582671675574521855 [1531,1471,127,73,43,31] 1531 4 ≠ 0

private theorem reach {b : ℕ} {fr : List (ℕ × ℕ × List ℕ × ℕ × ℕ)} (ok : Ground b fr) {p : ℕ} (hp : p.Prime)
    (high : 400 < p) (res : p%3=2) (far : 2^b < p) {T : Finset ℕ} (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (bal : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r)) (fixed : T.filter (·≤1531) = ({5,11,19,23,31,37,43,73,127,383,1471,1531} : Finset ℕ)) :
    ∃ s ∈ fr, SharpCheck.Inv T s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
  classical
  have normal : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using bal
  have profile := BalanceProfile.extract hp high res (by omega : 12 ≤ p) far allowed normal
  let cfg := SharpCheck.cfgOf 12 8 b (SharpCheck.tablesOf 8 b)
  have cuts : SharpCheck.CutOK cfg T := BalanceProfile.sharp_cuts (bits:=b) profile (by decide)
  have inv : SharpCheck.Inv T 15166992579077162926080 9479582671675574521855
      [1531,1471,127,73,43,31] 1531 4 := by
    unfold SharpCheck.Inv
    rw [fixed]
    decide +kernel
  by_contra no
  apply SharpCheck.run_sound (C:=cfg) profile (by change 2 ≤ 8; decide) cuts fr
    (fun s hs hi => no ⟨s,hs,hi⟩) 96 15166992579077162926080
    9479582671675574521855 [1531,1471,127,73,43,31] 1531 4 ?_ inv
  rw [← FastSharp.runOf_eq 12 8 b (SharpCheck.tablesOf 8 b)]
  exact ok

private theorem member {T : Finset ℕ} {n d last sp : ℕ} {ts : List ℕ}
    (hi : SharpCheck.Inv T n d ts last sp) (hl : last ∈ ts) : last ∈ T := by
  have hm : last ∈ ts.toFinset := List.mem_toFinset.mpr hl
  rw [hi.2.2.2.1] at hm
  unfold TernarySupport.tops at hm
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1

private theorem weight_subset_eq {A B : Finset ℕ} (h : A ⊆ B) (pos : ∀ x∈B,0<x)
    (eq : TernarySupport.weight A = TernarySupport.weight B) : A=B := by
  apply Finset.Subset.antisymm h
  intro x hx
  by_contra no
  have le := SharpCheck.weight_mono' (Finset.insert_subset hx h)
  rw [SharpCheck.weight_insert' no, ← eq] at le
  have wp : 0 < TernarySupport.weight A := by
    unfold TernarySupport.weight
    exact Finset.prod_pos (fun i _ => by positivity)
  have xp : (0:ℚ) < x := by exact_mod_cast pos x hx
  have ip : (0:ℚ) < 1/(x:ℚ) := by positivity
  nlinarith [mul_pos ip wp]

private theorem prefix_exact {T : Finset ℕ} {n d last sp : ℕ} {ts : List ℕ}
    (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) (fixed : T.filter (·≤1531) = ({5,11,19,23,31,37,43,73,127,383,1471,1531} : Finset ℕ)) (hi : SharpCheck.Inv T n d ts last sp)
    (lo : 1531 ≤ last) (hl : last ∈ ts) (ratio : (n:ℚ)/d = TernarySupport.weight (insert last ({5,11,19,23,31,37,43,73,127,383,1471,1531} : Finset ℕ))) :
    (T.filter (·≤last) = insert last ({5,11,19,23,31,37,43,73,127,383,1471,1531} : Finset ℕ)) := by
  symm
  apply weight_subset_eq
  · refine Finset.insert_subset (Finset.mem_filter.mpr ⟨member hi hl,le_rfl⟩) ?_
    intro x hx
    rw [← fixed] at hx
    obtain ⟨hT,hx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hT,hx.trans lo⟩
  · intro x hx
    have hh := (allowed x (Finset.mem_filter.mp hx).1).2.1
    omega
  · exact ratio.symm.trans hi.2.1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem ground49 : Ground 49 children := by decide +kernel

private theorem two_exact {p : ℕ} (hp : p.Prime) (high : 400<p) (res : p%3=2) (far : 2^49<p)
    {T : Finset ℕ} (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) (bal : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r)) (fixed : T.filter (·≤1531) = ({5,11,19,23,31,37,43,73,127,383,1471,1531} : Finset ℕ)) :
    (T.filter (·≤2063) = insert 2063 ({5,11,19,23,31,37,43,73,127,383,1471,1531} : Finset ℕ)) ∨ (T.filter (·≤3061) = insert 3061 ({5,11,19,23,31,37,43,73,127,383,1471,1531} : Finset ℕ)) := by
  obtain ⟨s,hs,hi⟩ := reach ground49 hp high res far allowed bal fixed
  simp [children] at hs
  rcases hs with rfl | rfl
  · exact Or.inl (prefix_exact allowed fixed hi (by decide) (by decide) (by decide +kernel))
  · exact Or.inr (prefix_exact allowed fixed hi (by decide) (by decide) (by decide +kernel))

end Prefix1471Next

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

/-- Exclude the window in which 2063 is the first support prime after 1531. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (·≤2063) = {5,11,19,23,31,37,43,73,127,383,1471,1531,2063} → False

/-- Exclude the window in which 3061 is the first support prime after 1531. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (·≤3061) = {5,11,19,23,31,37,43,73,127,383,1471,1531,3061} → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.H3 := by
  intro first second p hp high res far T allowed bal fixed
  have p49 : 2^49 < p := lt_of_le_of_lt (by decide : (2:ℕ)^49 ≤ 2^128) far
  rcases Prefix1471Next.two_exact hp high res p49 allowed bal fixed with h2063 | h3061
  · have same : insert 2063 ({5,11,19,23,31,37,43,73,127,383,1471,1531} : Finset ℕ) = ({5,11,19,23,31,37,43,73,127,383,1471,1531,2063} : Finset ℕ) := by decide
    exact first p hp high res far T allowed bal (h2063.trans same)
  · have same : insert 3061 ({5,11,19,23,31,37,43,73,127,383,1471,1531} : Finset ℕ) = ({5,11,19,23,31,37,43,73,127,383,1471,1531,3061} : Finset ℕ) := by decide
    exact second p hp high res far T allowed bal (h3061.trans same)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1
