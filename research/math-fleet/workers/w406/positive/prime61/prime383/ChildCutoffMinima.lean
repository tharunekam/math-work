import MathFleet.W406.HorizonFreePrice

/-! At the four level-40 children of W114's prime-383 row, the original
cutoffs are forced. Each contradiction uses disjoint resource charges from
TheBarLab's recurrence, including the Mersenne exponent charge.
W43 and W36 developed the search and W114 supplied the attained rows. -/
open Finset

namespace MathFleet.W406.Prime383Children
open MathFleet.W114

private theorem nonnegative {b D z H e : ℕ} {X : Finset ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds b 0 D X z H e cost rate) {f : ℕ} (hf : f ∈ X) : 0 ≤ cost f := by
  obtain ⟨_,hH,_,_,hc,_,_,_,_⟩ := row
  have pos : (1:ℚ) < H := by exact_mod_cast (show 1 < H by omega)
  exact (div_nonneg (by norm_num) (sub_nonneg.mpr pos.le)).trans (hc f hf)

private theorem budget {b D z H e : ℕ} {X : Finset ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds b 0 D X z H e cost rate) (cutoff : z ≤ 8191) :
    (8:ℚ)/24570 + (∑ f∈X,cost f) < 1-((D:ℚ)/(3^(0+1)*(∏f∈X,f):ℕ))/2 := by
  obtain ⟨he,_,_,_,_,mersenne,_,_,total⟩ := row
  have hmax : e ≤ 13 := by
    by_contra! larger
    have test := mersenne ⟨13,larger⟩
    change 8191 < z ∨ ¬Nat.Prime 8191 ∨ 8191 ∈ ({23,137,547} : Finset ℕ) at test
    rcases test with small | composite | excluded
    · omega
    · exact composite (by norm_num)
    · exact (by decide : 8191 ∉ ({23,137,547} : Finset ℕ)) excluded
  have low : (4:ℚ) ≤ 2^e := calc
    (4:ℚ) = 2^2 := by norm_num
    _ ≤ 2^e := pow_le_pow_right₀ (by norm_num) he
  have high : (2:ℚ)^e ≤ 8192 := calc
    (2:ℚ)^e ≤ 2^13 := pow_le_pow_right₀ (by norm_num) hmax
    _ = 8192 := by norm_num
  have expCharge : (8:ℚ)/24570 ≤ 8/(3*((2:ℚ)^e-2)) := by
    apply (le_div_iff₀ (show 0 < 3*((2:ℚ)^e-2) by linarith only [low])).2
    linarith only [high]
  have first : (0:ℚ) ≤ 1/(max 2097153 (min H (6*z-1)):ℕ) := by positivity
  have last : (0:ℚ) ≤ 1/(2:ℚ)^100 := by positivity
  norm_num only [Nat.cast_zero,zero_mul,zero_add] at total
  linarith only [total, expCharge, first, last]

private abbrev X487 : Finset ℕ := {13,43,47,127,151,383,487}

theorem cutoff_487 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 487 0 562949953421312 X487 z H e cost rate) : 3302 ≤ z := by
  by_contra! small
  have bound := budget row (by omega)
  have contained : ({13,127,151,43}:Finset ℕ) ⊆ X487 := by decide +kernel
  have selected := Finset.sum_le_sum_of_subset_of_nonneg (f:=cost) contained
    (fun f hf _ => nonnegative row hf)
  have strict : 1-((562949953421312:ℚ)/(3^(0+1)*(∏f∈X487,f):ℕ))/2 <
      (8:ℚ)/24570 + 2/(3301-1) + 2/(4831-1) + 2/(5503-1) := by decide +kernel
  have tight := lt_trans (lt_of_le_of_lt (add_le_add (le_refl (8/24570 : ℚ)) selected) bound) strict
  have p3301 := MathFleet.W406.ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3301) (U:={13,127})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨13,by decide⟩)
  have p4831 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨151,by decide⟩)
  have p5503 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨43,by decide⟩)
  norm_num [Finset.sum_insert] at tight p3301 p4831 p5503
  linarith only [tight, p3301, p4831, p5503]

private abbrev X751 : Finset ℕ := {13,43,61,127,151,383,751}

theorem cutoff_751 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 751 0 1125899906842624 X751 z H e cost rate) : 1952 ≤ z := by
  by_contra! small
  have bound := budget row (by omega)
  have contained : ({61,13,127,151}:Finset ℕ) ⊆ X751 := by decide +kernel
  have selected := Finset.sum_le_sum_of_subset_of_nonneg (f:=cost) contained
    (fun f hf _ => nonnegative row hf)
  have strict : 1-((1125899906842624:ℚ)/(3^(0+1)*(∏f∈X751,f):ℕ))/2 <
      (8:ℚ)/24570 + 2/(1951-1) + 2/(3301-1) + 2/(4831-1) := by decide +kernel
  have tight := lt_trans (lt_of_le_of_lt (add_le_add (le_refl (8/24570 : ℚ)) selected) bound) strict
  have p1951 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨61,by decide⟩)
  have p3301 := MathFleet.W406.ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3301) (U:={13,127})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨13,by decide⟩)
  have p4831 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨151,by decide⟩)
  norm_num [Finset.sum_insert] at tight p1951 p3301 p4831
  linarith only [tight, p1951, p3301, p4831]

private abbrev X1117 : Finset ℕ := {47,61,127,151,383,1117}

theorem cutoff_1117 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 1117 0 140737488355328 X1117 z H e cost rate) : 1532 ≤ z := by
  by_contra! small
  have bound := budget row (by omega)
  have contained : ({383,61,151}:Finset ℕ) ⊆ X1117 := by decide +kernel
  have selected := Finset.sum_le_sum_of_subset_of_nonneg (f:=cost) contained
    (fun f hf _ => nonnegative row hf)
  have strict : 1-((140737488355328:ℚ)/(3^(0+1)*(∏f∈X1117,f):ℕ))/2 <
      (8:ℚ)/24570 + 2/(1531-1) + 2/(1951-1) + 2/(4831-1) := by decide +kernel
  have tight := lt_trans (lt_of_le_of_lt (add_le_add (le_refl (8/24570 : ℚ)) selected) bound) strict
  have p1531 := MathFleet.W406.ForcedPrice.horizonFree (k:=2) (j:=0) (q:=1531) (U:={383})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨383,by decide⟩)
  have p1951 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨61,by decide⟩)
  have p4831 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨151,by decide⟩)
  norm_num [Finset.sum_insert] at tight p1531 p1951 p4831
  linarith only [tight, p1531, p1951, p4831]

private abbrev X1531 : Finset ℕ := {13,43,47,61,127,151,1531}

theorem cutoff_1531 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 1531 0 281474976710656 X1531 z H e cost rate) : 1952 ≤ z := by
  by_contra! small
  have bound := budget row (by omega)
  have contained : ({61,1531,13,127,151}:Finset ℕ) ⊆ X1531 := by decide +kernel
  have selected := Finset.sum_le_sum_of_subset_of_nonneg (f:=cost) contained
    (fun f hf _ => nonnegative row hf)
  have strict : 1-((281474976710656:ℚ)/(3^(0+1)*(∏f∈X1531,f):ℕ))/2 <
      (8:ℚ)/24570 + 2/(1951-1) + 2/(3061-1) + 2/(3301-1) + 2/(4831-1) := by decide +kernel
  have tight := lt_trans (lt_of_le_of_lt (add_le_add (le_refl (8/24570 : ℚ)) selected) bound) strict
  have p1951 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨61,by decide⟩)
  have p3061 := MathFleet.W406.ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3061) (U:={1531})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨1531,by decide⟩)
  have p3301 := MathFleet.W406.ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3301) (U:={13,127})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨13,by decide⟩)
  have p4831 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide +kernel)
    (Or.inr ⟨151,by decide⟩)
  norm_num [Finset.sum_insert] at tight p1951 p3061 p3301 p4831
  linarith only [tight, p1951, p3061, p3301, p4831]

end MathFleet.W406.Prime383Children
