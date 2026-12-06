import MathFleet.W406.Forced383

/-! Necessary successors of the registered finite-43 target. Each implication
holds for every certificate for TheBarLab's original local witness formula. -/
open Finset

namespace MathFleet.W406.ForcedPath
open MathFleet.W114

set_option maxRecDepth 32768

private abbrev X43 : Finset ℕ := {13,19,31,43}
private abbrev X47 : Finset ℕ := {13,19,31,43,47}
private abbrev X61 : Finset ℕ := {13,19,43,47,61}

private theorem indexBound (k n : ℕ) (h : 2^k ≤ n+1) : k < (n+1).log2+1 :=
  Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero n)).2 h)

private theorem denPos {H : ℕ} (h : 2 ≤ H) : 0 < (H:ℚ)-1 := by
  have lower : (1:ℚ)<H := by exact_mod_cast (show 1<H by omega)
  linarith

theorem budgetParts {b c D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ→ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate) :
    (c:ℚ)*rate + (∑ f∈X,cost f) <
      1 - ((D:ℚ)/(3^(c+1)*(∏ f∈X,f):ℕ))/2 ∧
    8/(3*((2:ℚ)^e-2)) < 1 - ((D:ℚ)/(3^(c+1)*(∏ f∈X,f):ℕ))/2 := by
  obtain ⟨he,hH,_,hr,hc,_,_,_,B⟩ := row
  have floorNonneg : 0 ≤ 2/((H:ℚ)-1) := div_nonneg (by norm_num) (denPos hH).le
  have chargeNonneg : 0 ≤ (c:ℚ)*rate + (∑ f∈X,cost f) :=
    add_nonneg (mul_nonneg (by positivity) (floorNonneg.trans hr))
      (Finset.sum_nonneg (fun f hf => floorNonneg.trans (hc f hf)))
  have large : 2 ≤ (2:ℚ)^e := by
    calc
      2 = (2:ℚ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have exNonneg : 0 ≤ (2:ℚ)^e-2 := sub_nonneg.mpr large
  have exCharge : (0:ℚ) ≤ 8/(3*((2:ℚ)^e-2)) := by positivity
  have firstCharge : (0:ℚ) ≤ 1/(max 2097153 (min H (6*z-1)):ℕ) := by positivity
  have lastCharge : (0:ℚ) ≤ 1/(2:ℚ)^100 := by positivity
  constructor <;> linarith only [B, exCharge, firstCharge, lastCharge, chargeNonneg]

theorem state43_forces47 {l : ℕ} (h : Derives (l+1) 43 2 16777216 X43) :
    Derives l 47 1 268435456 X47 := by
  rcases h with ht | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide : ¬2*(3^(2+1)*(∏f∈X43,f)) ≤ 16777216) ht)
  have total := (budgetParts row).1
  have budget := lt_trans total
    (show 1-((16777216:ℚ)/(3^(2+1)*(∏f∈X43,f):ℕ))/2 < 1/14 by decide +kernel)
  obtain ⟨_,hH,_,hr,hc,_,_,prices,_⟩ := row
  have floorNonneg : 0 ≤ 2/((H:ℚ)-1) := div_nonneg (by norm_num) (denPos hH).le
  have sumNonneg : 0 ≤ ∑ f∈X43,cost f :=
    Finset.sum_nonneg (fun f hf => floorNonneg.trans (hc f hf))
  have tight : 2*rate < (1:ℚ)/14 := by
    norm_num only [Nat.cast_ofNat] at budget
    linarith only [budget, sumNonneg]
  have H47 : 47 ≤ H := by
    by_contra! small
    have cap : (H:ℚ) ≤ 46 := by exact_mod_cast (show H≤46 by omega)
    have lower : (1:ℚ)/28 ≤ 2/((H:ℚ)-1) :=
      (le_div_iff₀ (denPos hH)).2 (by linarith)
    linarith only [tight,hr,lower]
  have z47 : 47 < z := by
    by_contra! small
    let k : Fin ((H+1).log2+1) := ⟨4,indexBound 4 H (by omega)⟩
    have p := prices k ⟨1, by decide⟩ ∅ (by decide) (by exact (show 1 ≤ (4 : ℕ) by decide +kernel))
      small H47 (by exact (show Nat.Prime 47 by decide +kernel)) (Or.inl (by exact (show (1 : ℕ) ≠ 0 by decide)))
    have charge : (1:ℚ)/23 ≤ rate := by
      norm_num [candidate,k] at p ⊢
      exact p
    linarith only [tight,charge]
  let k : Fin ((z+1).log2+1) := ⟨4,indexBound 4 z (by omega)⟩
  have next := edges k ⟨1, by decide⟩ ∅ (by decide) (by exact (show 1 ≤ (4 : ℕ) by decide +kernel))
      (by exact (show (43 : ℕ) < 47 by decide +kernel)) z47 (by exact (show Nat.Prime 47 by decide +kernel)) (by exact (show 47 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
  have same : insert 47 (X43 \ ∅) = X47 := by decide
  rw [← same]
  exact next

theorem state47_forces61 {l : ℕ} (h : Derives (l+1) 47 1 268435456 X47) :
    Derives l 61 1 536870912 X61 := by
  rcases h with ht | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide : ¬2*(3^(1+1)*(∏f∈X47,f)) ≤ 268435456) ht)
  have total := (budgetParts row).1
  have budget := lt_trans total
    (show 1-((268435456:ℚ)/(3^(1+1)*(∏f∈X47,f):ℕ))/2 < 1/25 by decide +kernel)
  obtain ⟨_,hH,_,hr,hc,_,_,prices,_⟩ := row
  have floorNonneg : 0 ≤ 2/((H:ℚ)-1) := div_nonneg (by norm_num) (denPos hH).le
  have subset : ({13,31}:Finset ℕ) ⊆ X47 := by decide
  have pairLeSum := Finset.sum_le_sum_of_subset_of_nonneg (f := cost) subset
    (fun f hf _ => floorNonneg.trans (hc f hf))
  have pairLe : cost 13 + cost 31 ≤ ∑ f∈X47,cost f := by
    simpa using pairLeSum
  have tight : rate + cost 13 + cost 31 < (1:ℚ)/25 := by
    simp only [Nat.cast_one,one_mul] at budget
    linarith only [budget,pairLe]
  have H103 : 103 ≤ H := by
    by_contra! small
    have cap : (H:ℚ) ≤ 102 := by exact_mod_cast (show H≤102 by omega)
    have lower : (1:ℚ)/75 ≤ 2/((H:ℚ)-1) :=
      (le_div_iff₀ (denPos hH)).2 (by linarith)
    linarith only [tight,hr,lower,hc 13 (by decide),hc 31 (by decide)]
  have z61 : 61 < z := by
    by_contra! small
    let k1 : Fin ((H+1).log2+1) := ⟨1,indexBound 1 H (by omega)⟩
    let k3 : Fin ((H+1).log2+1) := ⟨3,indexBound 3 H (by omega)⟩
    have a := prices k1 ⟨0, by decide⟩ {31} (by decide) (by exact (show 1 ≤ (1 : ℕ) by decide +kernel))
      small (show 61 ≤ H by omega) (by exact (show Nat.Prime 61 by decide +kernel)) (Or.inr ⟨31, by decide⟩)
    have d := prices k3 ⟨0, by decide⟩ {13} (by decide) (by exact (show 1 ≤ (3 : ℕ) by decide +kernel))
      (show z ≤ 103 by omega) H103 (by exact (show Nat.Prime 103 by decide +kernel)) (Or.inr ⟨13, by decide⟩)
    have p61 : (1:ℚ)/30 ≤ cost 31 := by
      norm_num [candidate,k1] at a ⊢
      exact a
    have p103 : (1:ℚ)/51 ≤ cost 13 := by
      norm_num [candidate,k3] at d ⊢
      exact d
    linarith only [tight,hr,floorNonneg,p61,p103]
  let k : Fin ((z+1).log2+1) := ⟨1,indexBound 1 z (by omega)⟩
  have next := edges k ⟨0, by decide⟩ {31} (by decide) (by exact (show 1 ≤ (1 : ℕ) by decide +kernel))
      (by exact (show (47 : ℕ) < 61 by decide +kernel)) z61 (by exact (show Nat.Prime 61 by decide +kernel)) (by exact (show 61 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
  have same : insert 61 (X47 \ {31}) = X61 := by decide
  rw [← same]
  exact next

theorem state61_forces_three {l : ℕ} (h : Derives (l+1) 61 1 536870912 X61) :
    Derives l 103 1 4294967296 {19,43,47,61,103} ∧
    Derives l 113 0 1073741824 {13,43,47,61,113} ∧
    Derives l 127 1 68719476736 {13,19,43,47,61,127} := by
  rcases h with ht | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide : ¬2*(3^(1+1)*(∏f∈X61,f)) ≤ 536870912) ht)
  have tight := lt_trans (budgetParts row).2
    (show 1-((536870912:ℚ)/(3^(1+1)*(∏f∈X61,f):ℕ))/2 < 1/48 by decide +kernel)
  obtain ⟨he,_,_,_,_,mers,_,_,_⟩ := row
  have e8 : 8 ≤ e := by
    by_contra! small
    have low : (2:ℚ)^2 ≤ 2^e := pow_le_pow_right₀ (by norm_num) he
    have hi : (2:ℚ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at low hi
    have pos : 0 < 3*((2:ℚ)^e-2) := by linarith
    have bottom : (1:ℚ)/48 ≤ 8/(3*((2:ℚ)^e-2)) :=
      (le_div_iff₀ pos).2 (by linarith)
    linarith only [tight,bottom]
  have z127 : 127 < z := by
    rcases mers ⟨7,by omega⟩ with hz | hn | hx
    · exact hz
    · exact False.elim (hn (by exact (show Nat.Prime 127 by decide +kernel)))
    · exact False.elim ((by decide : 127∉({23,137,547}:Finset ℕ)) hx)
  constructor
  · let k : Fin ((z+1).log2+1) := ⟨3,indexBound 3 z (by omega)⟩
    have next := edges k ⟨0, by decide⟩ {13} (by decide) (by exact (show 1 ≤ (3 : ℕ) by decide +kernel))
      (by exact (show (61 : ℕ) < 103 by decide +kernel)) (show 103<z by omega) (by exact (show Nat.Prime 103 by decide +kernel)) (by exact (show 103 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
    have same : insert 103 (X61 \ {13}) = ({19,43,47,61,103}:Finset ℕ) := by decide
    rw [← same]
    exact next
  constructor
  · let k : Fin ((z+1).log2+1) := ⟨1,indexBound 1 z (by omega)⟩
    have next := edges k ⟨1, by decide⟩ {19} (by decide) (by exact (show 1 ≤ (1 : ℕ) by decide +kernel))
      (by exact (show (61 : ℕ) < 113 by decide +kernel)) (show 113<z by omega) (by exact (show Nat.Prime 113 by decide +kernel)) (by exact (show 113 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
    have same : insert 113 (X61 \ {19}) = ({13,43,47,61,113}:Finset ℕ) := by decide
    rw [← same]
    exact next
  · let k : Fin ((z+1).log2+1) := ⟨7,indexBound 7 z (by omega)⟩
    have next := edges k ⟨0, by decide⟩ ∅ (by decide) (by exact (show 1 ≤ (7 : ℕ) by decide +kernel))
      (by exact (show (61 : ℕ) < 127 by decide +kernel)) z127 (by exact (show Nat.Prime 127 by decide +kernel)) (by exact (show 127 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
    have same : insert 127 (X61 \ ∅) = ({13,19,43,47,61,127}:Finset ℕ) := by decide
    rw [← same]
    exact next

/-- A witness of the public registered finite-43 target necessarily reaches the final heavy zero boundary. -/
theorem registered43_forces383
    (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2) :
    HasWitness 41 383 0 70368744177664 {13,43,47,61,127,151,383} := by
  have root := hasWitness_derives (target_iff_hasWitness.mp h)
  have next := state61_forces_three (state47_forces61 (state43_forces47 root))
  exact ForcedBoundary.witness127_forces383 (derives_hasWitness next.2.2)

end MathFleet.W406.ForcedPath
