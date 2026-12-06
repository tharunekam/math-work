import MathFleet.W406.HorizonFreePrice

/-! Exact minimum sizes of finite witness families for the prime-71 and
prime-103 successors of TheBarLab's finite-43 rule. W43, W36 and W114
developed the original certificates. The matching local rows use horizon-free
charges and a forced Mersenne exponent to certify the lower bounds. -/

open Finset
namespace MathFleet.W406.MinimumOuterArms
open MathFleet.W114

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

abbrev Support := Finset (ℕ × State)
abbrev active (s : Support) (l b c d : ℕ) (x : Finset ℕ) : Prop :=
  (l, ⟨b,c,d,x⟩) ∈ s

def Realizes (s : Support) (root : ℕ × State) : Prop :=
  root ∈ s ∧ (∀ t : State, (0,t) ∉ s) ∧
  ∀ l b c d x, active s (l+1) b c d x → Row (active s l) b c d x

private theorem fixedBudget {b c D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate)
    (small : z ≤ 127) :
    4/189 + ((c:ℚ)*rate + ∑ f∈X,cost f) <
      1 - ((D:ℚ)/(3^(c+1)*(∏ f∈X,f):ℕ))/2 := by
  obtain ⟨he,_,_,_,_,hm,_,_,budget⟩ := row
  have cap : e ≤ 7 := by
    by_contra! large
    have m := hm ⟨7,by omega⟩
    change 127 < z ∨ ¬ Nat.Prime 127 ∨ 127 ∈ ({23,137,547}:Finset ℕ) at m
    rcases m with below | composite | excluded
    · omega
    · exact composite (by decide +kernel)
    · exact (by decide : 127 ∉ ({23,137,547}:Finset ℕ)) excluded
  have exponentPrice : (4:ℚ)/189 ≤ 8/(3*((2:ℚ)^e-2)) := by
    interval_cases e <;> norm_num
  have first : (0:ℚ) ≤ 1/(max 2097153 (min H (6*z-1)):ℕ) := by positivity
  have last : (0:ℚ) ≤ 1/2^100 := by positivity
  linarith only [budget, exponentPrice, first, last]

private theorem necessary71 {F : Family} (hr : Row F 71 0 134217728 {13,19,31,43,71}) :
    F 103 0 1073741824 {19,31,43,71,103} ∧
    F 127 0 17179869184 {13,19,31,43,71,127} := by
  rcases hr with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide : ¬ 2*(3^(0+1)*(∏ f∈({13,19,31,43,71}:Finset ℕ),f)) ≤ 134217728) terminal)
  have cutoff : 127 < z := by
    by_contra! small
    have remaining := fixedBudget row small
    have p151 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=151) (U:={19})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨19,by decide⟩)
    have p283 := ForcedPrice.horizonFree (k:=2) (j:=0) (q:=283) (U:={71})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨71,by decide⟩)
    have p991 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨31,by decide⟩)
    have p1117 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=1117) (U:={13,43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨13,by decide⟩)
    norm_num [Finset.sum_insert, Finset.prod_insert] at remaining p151 p283 p991 p1117
    linarith only [remaining, p151, p283, p991, p1117]
  have ix (k : ℕ) (hk : 2^k ≤ z+1) : k < (z+1).log2+1 :=
    Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero z)).2 hk)
  have e103 := edges ⟨3,ix 3 (by omega)⟩ ⟨0,by decide⟩ ({13} : Finset ℕ) (by decide)
    (show 1 ≤ (3:ℕ) by decide) (show 71 < (103:ℕ) by decide)
    (show 103 < z by omega) (show Nat.Prime 103 by decide +kernel)
    (show 103 ∉ ({23,137,547}:Finset ℕ) by decide)
  have next103 : F 103 0 1073741824 {19,31,43,71,103} := by
    rw [show ({19,31,43,71,103}:Finset ℕ) = insert 103 (({13,19,31,43,71}:Finset ℕ) \ ({13} : Finset ℕ)) by decide]
    exact e103
  have e127 := edges ⟨7,ix 7 (by omega)⟩ ⟨0,by decide⟩ (∅ : Finset ℕ) (by decide)
    (show 1 ≤ (7:ℕ) by decide) (show 71 < (127:ℕ) by decide)
    (show 127 < z by omega) (show Nat.Prime 127 by decide +kernel)
    (show 127 ∉ ({23,137,547}:Finset ℕ) by decide)
  have next127 : F 127 0 17179869184 {13,19,31,43,71,127} := by
    rw [show ({13,19,31,43,71,127}:Finset ℕ) = insert 127 (({13,19,31,43,71}:Finset ℕ) \ (∅ : Finset ℕ)) by decide]
    exact e127
  exact ⟨next103,next127⟩

private theorem necessaryInner103 {F : Family} (hr : Row F 103 0 1073741824 {19,31,43,71,103}) :
    F 127 0 137438953472 {19,31,43,71,103,127} := by
  rcases hr with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide : ¬ 2*(3^(0+1)*(∏ f∈({19,31,43,71,103}:Finset ℕ),f)) ≤ 1073741824) terminal)
  have cutoff : 127 < z := by
    by_contra! small
    have remaining := fixedBudget row small
    have p151 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=151) (U:={19})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨19,by decide⟩)
    have p283 := ForcedPrice.horizonFree (k:=2) (j:=0) (q:=283) (U:={71})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨71,by decide⟩)
    have p823 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=823) (U:={103})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨103,by decide⟩)
    have p991 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨31,by decide⟩)
    have p5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨43,by decide⟩)
    norm_num [Finset.sum_insert, Finset.prod_insert] at remaining p151 p283 p823 p991 p5503
    linarith only [remaining, p151, p283, p823, p991, p5503]
  have ix (k : ℕ) (hk : 2^k ≤ z+1) : k < (z+1).log2+1 :=
    Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero z)).2 hk)
  have e127 := edges ⟨7,ix 7 (by omega)⟩ ⟨0,by decide⟩ (∅ : Finset ℕ) (by decide)
    (show 1 ≤ (7:ℕ) by decide) (show 103 < (127:ℕ) by decide)
    (show 127 < z by omega) (show Nat.Prime 127 by decide +kernel)
    (show 127 ∉ ({23,137,547}:Finset ℕ) by decide)
  have next127 : F 127 0 137438953472 {19,31,43,71,103,127} := by
    rw [show ({19,31,43,71,103,127}:Finset ℕ) = insert 127 (({19,31,43,71,103}:Finset ℕ) \ (∅ : Finset ℕ)) by decide]
    exact e127
  exact next127

private theorem necessary103 {F : Family} (hr : Row F 103 2 134217728 {19,31,43,103}) :
    F 113 1 268435456 {31,43,103,113} ∧
    F 127 2 17179869184 {19,31,43,103,127} := by
  rcases hr with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide : ¬ 2*(3^(2+1)*(∏ f∈({19,31,43,103}:Finset ℕ),f)) ≤ 134217728) terminal)
  have cutoff : 127 < z := by
    by_contra! small
    have remaining := fixedBudget row small
    have p151 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=151) (U:={19})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨19,by decide⟩)
    have p191 := ForcedPrice.horizonFree (k:=6) (j:=1) (q:=191) (U:=∅)
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inl (by decide))
    have p823 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=823) (U:={103})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨103,by decide⟩)
    have p991 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨31,by decide⟩)
    have p5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
      (by decide +kernel) (Or.inr ⟨43,by decide⟩)
    norm_num [Finset.sum_insert, Finset.prod_insert] at remaining p151 p191 p823 p991 p5503
    linarith only [remaining, p151, p191, p823, p991, p5503]
  have ix (k : ℕ) (hk : 2^k ≤ z+1) : k < (z+1).log2+1 :=
    Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero z)).2 hk)
  have e113 := edges ⟨1,ix 1 (by omega)⟩ ⟨1,by decide⟩ ({19} : Finset ℕ) (by decide)
    (show 1 ≤ (1:ℕ) by decide) (show 103 < (113:ℕ) by decide)
    (show 113 < z by omega) (show Nat.Prime 113 by decide +kernel)
    (show 113 ∉ ({23,137,547}:Finset ℕ) by decide)
  have next113 : F 113 1 268435456 {31,43,103,113} := by
    rw [show ({31,43,103,113}:Finset ℕ) = insert 113 (({19,31,43,103}:Finset ℕ) \ ({19} : Finset ℕ)) by decide]
    exact e113
  have e127 := edges ⟨7,ix 7 (by omega)⟩ ⟨0,by decide⟩ (∅ : Finset ℕ) (by decide)
    (show 1 ≤ (7:ℕ) by decide) (show 103 < (127:ℕ) by decide)
    (show 127 < z by omega) (show Nat.Prime 127 by decide +kernel)
    (show 127 ∉ ({23,137,547}:Finset ℕ) by decide)
  have next127 : F 127 2 17179869184 {19,31,43,103,127} := by
    rw [show ({19,31,43,103,127}:Finset ℕ) = insert 127 (({19,31,43,103}:Finset ℕ) \ (∅ : Finset ℕ)) by decide]
    exact e127
  exact ⟨next113,next127⟩

private theorem fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
    (P : Fin m → Fin n → Finset ℕ → Prop)
    (d : ∀ k j U, Decidable (P k j U))
    (empty : ((((Finset.univ : Finset (Fin m)).product
      (Finset.univ : Finset (Fin n))).product S).filter
        (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
    ∀ k j U, U ∈ S → P k j U := by
  intro k j U member
  haveI : Decidable (P k j U) := d k j U
  by_cases good : P k j U
  · exact good
  · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
    have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
        (Finset.univ : Finset (Fin n))).product S).filter
          (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
    exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)

private def support71 : Support :=
  {(45, ⟨71,0,134217728,{13,19,31,43,71}⟩),
  (44, ⟨103,0,1073741824,{19,31,43,71,103}⟩),
  (43, ⟨127,0,137438953472,{19,31,43,71,103,127}⟩),
  (44, ⟨127,0,17179869184,{13,19,31,43,71,127}⟩)}

private theorem attains71 : Realizes support71 (45, ⟨71,0,134217728,{13,19,31,43,71}⟩) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro st h
    simp [support71] at h
  · intro l b c D X h
    simp only [active, support71, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, State.mk.injEq] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 44 := by omega
      refine Or.inr ⟨128, 291, 13,
        (fun f => ((if f = 19 then 55 else if f = 71 then 30 else 29) : ℚ) / 4096), (29/4096 : ℚ),
        ⟨by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 493, 13,
        (fun f => ((if f = 19 then 55 else if f = 71 then 30 else 17) : ℚ) / 4096), (17/4096 : ℚ),
        ⟨by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨128, 4339, 13,
        (fun f => ((if f = 19 then 874 else if f = 31 then 133 else if f = 71 then 465 else if f = 103 then 160 else 31) : ℚ) / 65536), (31/65536 : ℚ),
        ⟨by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hp hx
      omega
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 578, 13,
        (fun f => ((if f = 19 then 110 else if f = 71 then 59 else 29) : ℚ) / 8192), (29/8192 : ℚ),
        ⟨by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hp hx
      omega

theorem minimum71 :
    (∃ s : Support, Realizes s (45, ⟨71,0,134217728,{13,19,31,43,71}⟩) ∧ s.card = 4) ∧
    ∀ s : Support, Realizes s (45, ⟨71,0,134217728,{13,19,31,43,71}⟩) → 4 ≤ s.card := by
  refine ⟨⟨support71,attains71,by decide +kernel⟩, ?_⟩
  rintro s ⟨state71,_,next⟩
  obtain ⟨c103,c127⟩ := necessary71 (next 44 71 0 134217728 {13,19,31,43,71} state71)
  have d127 := necessaryInner103 (next 43 103 0 1073741824 {19,31,43,71,103} c103)
  have subset : support71 ⊆ s := by
    intro t ht
    simp only [support71, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  simpa only [show support71.card = 4 by decide +kernel] using Finset.card_le_card subset

private def support103 : Support :=
  {(45, ⟨103,2,134217728,{19,31,43,103}⟩),
  (44, ⟨113,1,268435456,{31,43,103,113}⟩),
  (44, ⟨127,2,17179869184,{19,31,43,103,127}⟩)}

private theorem attains103 : Realizes support103 (45, ⟨103,2,134217728,{19,31,43,103}⟩) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro st h
    simp [support103] at h
  · intro l b c D X h
    simp only [active, support103, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, State.mk.injEq] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 44 := by omega
      refine Or.inr ⟨128, 513, 13,
        (fun f => ((if f = 19 then 14 else 4) : ℚ) / 1024), (11/1024 : ℚ),
        ⟨by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
      refine fromFinite _ _ (fun k j U => ?_) ?_
      · infer_instance
      · decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨114, 1616, 7,
        (fun f => ((if f = 31 then 67 else if f = 103 then 80 else 41) : ℚ) / 32768), (345/32768 : ℚ),
        ⟨by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hp hx
      omega
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 11616, 13,
        (fun f => ((if f = 31 then 1060 else if f = 43 then 191 else if f = 103 then 1276 else if f = 127 then 91 else 6991) : ℚ) / 524288), (5519/524288 : ℚ),
        ⟨by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hp hx
      omega

theorem minimum103 :
    (∃ s : Support, Realizes s (45, ⟨103,2,134217728,{19,31,43,103}⟩) ∧ s.card = 3) ∧
    ∀ s : Support, Realizes s (45, ⟨103,2,134217728,{19,31,43,103}⟩) → 3 ≤ s.card := by
  refine ⟨⟨support103,attains103,by decide +kernel⟩, ?_⟩
  rintro s ⟨state103,_,next⟩
  obtain ⟨c113,c127⟩ := necessary103 (next 44 103 2 134217728 {19,31,43,103} state103)
  have subset : support103 ⊆ s := by
    intro t ht
    simp only [support103, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  simpa only [show support103.card = 3 by decide +kernel] using Finset.card_le_card subset

end MathFleet.W406.MinimumOuterArms
