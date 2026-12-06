import MathFleet.W406.NecessaryCutoff
import MathFleet.W114.WitnessDerives

/-! A lower bound on the fuel of every witness for TheBarLab's finite prime-47
state. The concrete implications follow by disjoint horizon-independent charges,
Mersenne primes and the canonical strict budget. W43, W36 and W114 contributed
the existing witness construction. -/
open Finset
namespace MathFleet.W406.UnavoidableDepth
open MathFleet.W114 MathFleet.W406.ForcedForest
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem pricesNonnegative {b c D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate) :
    0 ≤ rate ∧ ∀ f∈X, 0 ≤ cost f := by
  obtain ⟨_,hH,_,hr,hc,_,_,_,_⟩ := row
  have pos : (0:ℚ) < (H:ℚ)-1 := by
    apply sub_pos.mpr
    exact_mod_cast (show (1:ℕ) < H by omega)
  have floor : (0:ℚ) ≤ 2/((H:ℚ)-1) := div_nonneg (by norm_num) pos.le
  exact ⟨floor.trans hr,fun f hf => floor.trans (hc f hf)⟩

private theorem nonnegativeTail {b c D z H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate) :
    (0:ℚ) ≤ 8/(3*((2:ℚ)^e-2)) := by
  obtain ⟨he,_,_,_,_,_,_,_,_⟩ := row
  have large : (2:ℚ)^1 ≤ 2^e := pow_le_pow_right₀ (by norm_num) (by omega)
  have hn : (0:ℚ) ≤ 2^e-2 := by simpa only [pow_one,sub_nonneg] using large
  positivity

private theorem edgeAt {F : Family} {b c D z k j p : ℕ} {X U : Finset ℕ}
    (h : Edges F b c D X z) (hU : U ∈ X.powerset) (hk : 1 ≤ k) (hj : j ≤ c)
    (pow : 2^k ≤ p+1) (value : candidate k j U = p)
    (lower : b < p) (upper : p < z) (prime : Nat.Prime p)
    (outside : p ∉ ({23,137,547} : Finset ℕ)) :
    F p (c-j) (D*2^k) (insert p (X \ U)) := by
  let ki : Fin ((z+1).log2+1) := ⟨k,Nat.lt_succ_of_le
    ((Nat.le_log2 (Nat.succ_ne_zero z)).2 (le_trans pow (by omega)))⟩
  let ji : Fin (c+1) := ⟨j,by omega⟩
  have out := h ki ji U hU
  dsimp only at out
  change 1 ≤ k → b < candidate k j U → candidate k j U < z →
    Nat.Prime (candidate k j U) → candidate k j U ∉ ({23,137,547}:Finset ℕ) →
    F (candidate k j U) (c-j) (D*2^k) (insert (candidate k j U) (X \ U)) at out
  rw [value] at out
  exact out hk lower upper prime outside

private theorem p61 : Nat.Prime 61 := by decide +kernel
private theorem p127 : Nat.Prime 127 := by decide +kernel
private theorem p151 : Nat.Prime 151 := by decide +kernel
private theorem p191 : Nat.Prime 191 := by decide +kernel
private theorem p383 : Nat.Prime 383 := by decide +kernel
private theorem p487 : Nat.Prime 487 := by decide +kernel
private theorem p607 : Nat.Prime 607 := by decide +kernel
private theorem p751 : Nat.Prime 751 := by decide +kernel
private theorem p761 : Nat.Prime 761 := by decide +kernel
private theorem p991 : Nat.Prime 991 := by decide +kernel
private theorem p1117 : Nat.Prime 1117 := by decide +kernel
private theorem p1531 : Nat.Prime 1531 := by decide +kernel
private theorem p1663 : Nat.Prime 1663 := by decide +kernel
private theorem p1951 : Nat.Prime 1951 := by decide +kernel
private theorem p3061 : Nat.Prime 3061 := by decide +kernel
private theorem p3301 : Nat.Prime 3301 := by decide +kernel
private theorem p4831 : Nat.Prime 4831 := by decide +kernel
private theorem p5503 : Nat.Prime 5503 := by decide +kernel
private theorem p6007 : Nat.Prime 6007 := by decide +kernel
private theorem p6121 : Nat.Prime 6121 := by decide +kernel
private theorem p6343 : Nat.Prime 6343 := by decide +kernel
private theorem p8191 : Nat.Prime 8191 := by decide +kernel
private theorem p9661 : Nat.Prime 9661 := by decide +kernel
private theorem p12241 : Nat.Prime 12241 := by decide +kernel
private theorem p15607 : Nat.Prime 15607 := by decide +kernel
private theorem p16381 : Nat.Prime 16381 := by decide +kernel
private theorem p48991 : Nat.Prime 48991 := by decide +kernel
private theorem p71551 : Nat.Prime 71551 := by decide +kernel
private theorem p97927 : Nat.Prime 97927 := by decide +kernel
private theorem p98047 : Nat.Prime 98047 := by decide +kernel
private theorem p131071 : Nat.Prime 131071 := by decide +kernel
private theorem p154591 : Nat.Prime 154591 := by decide +kernel
private theorem p190753 : Nat.Prime 190753 := by decide +kernel
private theorem p249727 : Nat.Prime 249727 := by decide +kernel
private theorem p251263 : Nat.Prime 251263 := by decide +kernel
private theorem p262111 : Nat.Prime 262111 := by decide +kernel
private theorem p391711 : Nat.Prime 391711 := by decide +kernel
private theorem p524287 : Nat.Prime 524287 := by decide +kernel
private theorem p572311 : Nat.Prime 572311 := by decide +kernel
private theorem p783421 : Nat.Prime 783421 := by decide +kernel
private theorem p783487 : Nat.Prime 783487 := by decide +kernel
private theorem p1236727 : Nat.Prime 1236727 := by decide +kernel
private theorem p1397761 : Nat.Prime 1397761 := by decide +kernel
private theorem p1566847 : Nat.Prime 1566847 := by decide +kernel
private theorem p2289247 : Nat.Prime 2289247 := by decide +kernel
private theorem p2473453 : Nat.Prime 2473453 := by decide +kernel
private theorem p3995647 : Nat.Prime 3995647 := by decide +kernel
private theorem p4194271 : Nat.Prime 4194271 := by decide +kernel
private theorem p6152191 : Nat.Prime 6152191 := by decide +kernel
private theorem p6267367 : Nat.Prime 6267367 := by decide +kernel
private theorem p11721607 : Nat.Prime 11721607 := by decide +kernel
private theorem p13631383 : Nat.Prime 13631383 := by decide +kernel
private theorem p16777183 : Nat.Prime 16777183 := by decide +kernel
private theorem p19633183 : Nat.Prime 19633183 := by decide +kernel
private theorem p33548287 : Nat.Prime 33548287 := by decide +kernel
private theorem p33554167 : Nat.Prime 33554167 := by decide +kernel
private theorem p44728351 : Nat.Prime 44728351 := by decide +kernel
private theorem p49217527 : Nat.Prime 49217527 := by decide +kernel
private theorem p63918661 : Nat.Prime 63918661 := by decide +kernel
private theorem p109051903 : Nat.Prime 109051903 := by decide +kernel
private theorem p196870111 : Nat.Prime 196870111 := by decide +kernel
private theorem p200555743 : Nat.Prime 200555743 := by decide +kernel
private theorem p255721471 : Nat.Prime 255721471 := by decide +kernel
private theorem p257239111 : Nat.Prime 257239111 := by decide +kernel
private theorem p314128657 : Nat.Prime 314128657 := by decide +kernel
private theorem p511442941 : Nat.Prime 511442941 := by decide +kernel
private theorem p514478221 : Nat.Prime 514478221 := by decide +kernel
private theorem p1028956441 : Nat.Prime 1028956441 := by decide +kernel
private theorem p1073733343 : Nat.Prime 1073733343 := by decide +kernel
private theorem p1604445943 : Nat.Prime 1604445943 := by decide +kernel
private theorem p2057912881 : Nat.Prime 2057912881 := by decide +kernel
private theorem p2147483647 : Nat.Prime 2147483647 := by decide +kernel

private theorem step0 {l : ℕ} (start : Derives (l+1) 47 1 268435456 {13,19,31,43,47}) :
    Derives l 61 1 536870912 {13,19,43,47,61} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(1+1)*(∏ f∈({13,19,31,43,47}:Finset ℕ),f)) ≤ 268435456) stop)
  have tail (small : z ≤ 127) : (8/(3*((2:ℚ)^7-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=7) row (le_trans small (by decide +kernel)) p127 (by decide +kernel)
  have charge (small : z ≤ 127) : (2/(1117-1):ℚ) + (2/(191-1):ℚ) + (2/(151-1):ℚ) + (2/(991-1):ℚ) + (2/(751-1):ℚ) ≤ (1:ℚ)*rate + ∑ f∈({13,19,31,43,47}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h19 := cn 19 (by decide)
    have h31 := cn 31 (by decide)
    have h43 := cn 43 (by decide)
    have h47 := cn 47 (by decide)
    have a1117 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=1117) (U:={13,43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1117 (Or.inr ⟨13,by decide⟩)
    have a191 := ForcedPrice.horizonFree (k:=6) (j:=1) (q:=191) (U:=∅)
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p191 (Or.inl (by decide))
    have a151 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=151) (U:={19})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p151 (Or.inr ⟨19,by decide⟩)
    have a991 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p991 (Or.inr ⟨31,by decide⟩)
    have a751 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p751 (Or.inr ⟨47,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1117 a191 a151 a991 a751 ⊢
    <;> linarith only [rn,h13,h19,h31,h43,h47,a1117,a191,a151,a991,a751]
  have cut : 127 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=61) (U:={31}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p61 (by decide)
  rw [show ({13,19,43,47,61}:Finset ℕ) = insert 61 (({13,19,31,43,47}:Finset ℕ) \ ({31}:Finset ℕ)) by decide]
  exact out

private theorem step1 {l : ℕ} (start : Derives (l+1) 61 1 536870912 {13,19,43,47,61}) :
    Derives l 127 1 68719476736 {13,19,43,47,61,127} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(1+1)*(∏ f∈({13,19,43,47,61}:Finset ℕ),f)) ≤ 536870912) stop)
  have tail (small : z ≤ 191) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 191) : (2/(1117-1):ℚ) + (2/(191-1):ℚ) + (2/(607-1):ℚ) + (2/(751-1):ℚ) + (2/(487-1):ℚ) ≤ (1:ℚ)*rate + ∑ f∈({13,19,43,47,61}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h19 := cn 19 (by decide)
    have h43 := cn 43 (by decide)
    have h47 := cn 47 (by decide)
    have h61 := cn 61 (by decide)
    have a1117 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=1117) (U:={13,43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1117 (Or.inr ⟨13,by decide⟩)
    have a191 := ForcedPrice.horizonFree (k:=6) (j:=1) (q:=191) (U:=∅)
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p191 (Or.inl (by decide))
    have a607 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=607) (U:={19})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p607 (Or.inr ⟨19,by decide⟩)
    have a751 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p751 (Or.inr ⟨47,by decide⟩)
    have a487 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=487) (U:={61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p487 (Or.inr ⟨61,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1117 a191 a607 a751 a487 ⊢
    <;> linarith only [rn,h13,h19,h43,h47,h61,a1117,a191,a607,a751,a487]
  have cut : 191 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=7) (j:=0) (p:=127) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p127 (by decide)
  rw [show ({13,19,43,47,61,127}:Finset ℕ) = insert 127 (({13,19,43,47,61}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
  exact out

private theorem step2 {l : ℕ} (start : Derives (l+1) 127 1 68719476736 {13,19,43,47,61,127}) :
    Derives l 151 1 549755813888 {13,43,47,61,127,151} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(1+1)*(∏ f∈({13,19,43,47,61,127}:Finset ℕ),f)) ≤ 68719476736) stop)
  have tail (small : z ≤ 487) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 487) : (2/(761-1):ℚ) + (2/(1117-1):ℚ) + (2/(607-1):ℚ) + (2/(751-1):ℚ) + (2/(487-1):ℚ) ≤ (1:ℚ)*rate + ∑ f∈({13,19,43,47,61,127}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h19 := cn 19 (by decide)
    have h43 := cn 43 (by decide)
    have h47 := cn 47 (by decide)
    have h61 := cn 61 (by decide)
    have h127 := cn 127 (by decide)
    have a761 := ForcedPrice.horizonFree (k:=1) (j:=1) (q:=761) (U:={127})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p761 (Or.inl (by decide))
    have a1117 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=1117) (U:={13,43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1117 (Or.inr ⟨13,by decide⟩)
    have a607 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=607) (U:={19})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p607 (Or.inr ⟨19,by decide⟩)
    have a751 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p751 (Or.inr ⟨47,by decide⟩)
    have a487 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=487) (U:={61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p487 (Or.inr ⟨61,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a761 a1117 a607 a751 a487 ⊢
    <;> linarith only [rn,h13,h19,h43,h47,h61,h127,a761,a1117,a607,a751,a487]
  have cut : 487 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=3) (j:=0) (p:=151) (U:={19}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p151 (by decide)
  rw [show ({13,43,47,61,127,151}:Finset ℕ) = insert 151 (({13,19,43,47,61,127}:Finset ℕ) \ ({19}:Finset ℕ)) by decide]
  exact out

private theorem step3 {l : ℕ} (start : Derives (l+1) 151 1 549755813888 {13,43,47,61,127,151}) :
    Derives l 383 0 70368744177664 {13,43,47,61,127,151,383} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(1+1)*(∏ f∈({13,43,47,61,127,151}:Finset ℕ),f)) ≤ 549755813888) stop)
  have tail (small : z ≤ 751) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 751) : (2/(761-1):ℚ) + (2/(1117-1):ℚ) + (2/(751-1):ℚ) + (2/(1951-1):ℚ) + (2/(4831-1):ℚ) ≤ (1:ℚ)*rate + ∑ f∈({13,43,47,61,127,151}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h43 := cn 43 (by decide)
    have h47 := cn 47 (by decide)
    have h61 := cn 61 (by decide)
    have h127 := cn 127 (by decide)
    have h151 := cn 151 (by decide)
    have a761 := ForcedPrice.horizonFree (k:=1) (j:=1) (q:=761) (U:={127})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p761 (Or.inl (by decide))
    have a1117 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=1117) (U:={13,43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1117 (Or.inr ⟨13,by decide⟩)
    have a751 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p751 (Or.inr ⟨47,by decide⟩)
    have a1951 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1951 (Or.inr ⟨61,by decide⟩)
    have a4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4831 (Or.inr ⟨151,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a761 a1117 a751 a1951 a4831 ⊢
    <;> linarith only [rn,h13,h43,h47,h61,h127,h151,a761,a1117,a751,a1951,a4831]
  have cut : 751 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=7) (j:=1) (p:=383) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p383 (by decide)
  rw [show ({13,43,47,61,127,151,383}:Finset ℕ) = insert 383 (({13,43,47,61,127,151}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
  exact out

private theorem step4 {l : ℕ} (start : Derives (l+1) 383 0 70368744177664 {13,43,47,61,127,151,383}) :
    Derives l 751 0 1125899906842624 {13,43,61,127,151,383,751} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,43,47,61,127,151,383}:Finset ℕ),f)) ≤ 70368744177664) stop)
  have tail (small : z ≤ 1531) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 1531) : (2/(1663-1):ℚ) + (2/(5503-1):ℚ) + (2/(1951-1):ℚ) + (2/(4831-1):ℚ) + (2/(1531-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,47,61,127,151,383}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h43 := cn 43 (by decide)
    have h47 := cn 47 (by decide)
    have h61 := cn 61 (by decide)
    have h127 := cn 127 (by decide)
    have h151 := cn 151 (by decide)
    have h383 := cn 383 (by decide)
    have a1663 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=1663) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1663 (Or.inr ⟨13,by decide⟩)
    have a5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p5503 (Or.inr ⟨43,by decide⟩)
    have a1951 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1951 (Or.inr ⟨61,by decide⟩)
    have a4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4831 (Or.inr ⟨151,by decide⟩)
    have a1531 := ForcedPrice.horizonFree (k:=2) (j:=0) (q:=1531) (U:={383})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1531 (Or.inr ⟨383,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1663 a5503 a1951 a4831 a1531 ⊢
    <;> linarith only [rn,h13,h43,h47,h61,h127,h151,h383,a1663,a5503,a1951,a4831,a1531]
  have cut : 1531 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=4) (j:=0) (p:=751) (U:={47}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p751 (by decide)
  rw [show ({13,43,61,127,151,383,751}:Finset ℕ) = insert 751 (({13,43,47,61,127,151,383}:Finset ℕ) \ ({47}:Finset ℕ)) by decide]
  exact out

private theorem step5 {l : ℕ} (start : Derives (l+1) 751 0 1125899906842624 {13,43,61,127,151,383,751}) :
    Derives l 1531 0 4503599627370496 {13,43,61,127,151,751,1531} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,43,61,127,151,383,751}:Finset ℕ),f)) ≤ 1125899906842624) stop)
  have tail (small : z ≤ 1951) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 1951) : (2/(3301-1):ℚ) + (2/(5503-1):ℚ) + (2/(1951-1):ℚ) + (2/(4831-1):ℚ) + (2/(98047-1):ℚ) + (2/(6007-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,61,127,151,383,751}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h43 := cn 43 (by decide)
    have h61 := cn 61 (by decide)
    have h127 := cn 127 (by decide)
    have h151 := cn 151 (by decide)
    have h383 := cn 383 (by decide)
    have h751 := cn 751 (by decide)
    have a3301 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3301) (U:={13,127})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p3301 (Or.inr ⟨13,by decide⟩)
    have a5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p5503 (Or.inr ⟨43,by decide⟩)
    have a1951 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1951 (Or.inr ⟨61,by decide⟩)
    have a4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4831 (Or.inr ⟨151,by decide⟩)
    have a98047 := ForcedPrice.horizonFree (k:=8) (j:=0) (q:=98047) (U:={383})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p98047 (Or.inr ⟨383,by decide⟩)
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a3301 a5503 a1951 a4831 a98047 a6007 ⊢
    <;> linarith only [rn,h13,h43,h61,h127,h151,h383,h751,a3301,a5503,a1951,a4831,a98047,a6007]
  have cut : 1951 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=2) (j:=0) (p:=1531) (U:={383}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p1531 (by decide)
  rw [show ({13,43,61,127,151,751,1531}:Finset ℕ) = insert 1531 (({13,43,61,127,151,383,751}:Finset ℕ) \ ({383}:Finset ℕ)) by decide]
  exact out

private theorem step6 {l : ℕ} (start : Derives (l+1) 1531 0 4503599627370496 {13,43,61,127,151,751,1531}) :
    Derives l 1951 0 144115188075855872 {13,43,127,151,751,1531,1951} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,43,61,127,151,751,1531}:Finset ℕ),f)) ≤ 4503599627370496) stop)
  have tail (small : z ≤ 4831) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 4831) : (2/(6343-1):ℚ) + (2/(5503-1):ℚ) + (2/(4831-1):ℚ) + (2/(6007-1):ℚ) + (2/(48991-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,61,127,151,751,1531}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h43 := cn 43 (by decide)
    have h61 := cn 61 (by decide)
    have h127 := cn 127 (by decide)
    have h151 := cn 151 (by decide)
    have h751 := cn 751 (by decide)
    have h1531 := cn 1531 (by decide)
    have a6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6343 (Or.inr ⟨13,by decide⟩)
    have a5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p5503 (Or.inr ⟨43,by decide⟩)
    have a4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4831 (Or.inr ⟨151,by decide⟩)
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    have a48991 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=48991) (U:={1531})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p48991 (Or.inr ⟨1531,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a6343 a5503 a4831 a6007 a48991 ⊢
    <;> linarith only [rn,h13,h43,h61,h127,h151,h751,h1531,a6343,a5503,a4831,a6007,a48991]
  have cut : 4831 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=5) (j:=0) (p:=1951) (U:={61}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p1951 (by decide)
  rw [show ({13,43,127,151,751,1531,1951}:Finset ℕ) = insert 1951 (({13,43,61,127,151,751,1531}:Finset ℕ) \ ({61}:Finset ℕ)) by decide]
  exact out

private theorem step7 {l : ℕ} (start : Derives (l+1) 1951 0 144115188075855872 {13,43,127,151,751,1531,1951}) :
    Derives l 3061 0 288230376151711744 {13,43,127,151,751,1951,3061} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,43,127,151,751,1531,1951}:Finset ℕ),f)) ≤ 144115188075855872) stop)
  have tail (small : z ≤ 5503) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 5503) : (2/(251263-1):ℚ) + (2/(5503-1):ℚ) + (2/(6007-1):ℚ) + (2/(48991-1):ℚ) + (2/(15607-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,127,151,751,1531,1951}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h43 := cn 43 (by decide)
    have h127 := cn 127 (by decide)
    have h151 := cn 151 (by decide)
    have h751 := cn 751 (by decide)
    have h1531 := cn 1531 (by decide)
    have h1951 := cn 1951 (by decide)
    have a251263 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=251263) (U:={13,151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p251263 (Or.inr ⟨13,by decide⟩)
    have a5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p5503 (Or.inr ⟨43,by decide⟩)
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    have a48991 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=48991) (U:={1531})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p48991 (Or.inr ⟨1531,by decide⟩)
    have a15607 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=15607) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15607 (Or.inr ⟨1951,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a251263 a5503 a6007 a48991 a15607 ⊢
    <;> linarith only [rn,h13,h43,h127,h151,h751,h1531,h1951,a251263,a5503,a6007,a48991,a15607]
  have cut : 5503 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=3061) (U:={1531}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p3061 (by decide)
  rw [show ({13,43,127,151,751,1951,3061}:Finset ℕ) = insert 3061 (({13,43,127,151,751,1531,1951}:Finset ℕ) \ ({1531}:Finset ℕ)) by decide]
  exact out

private theorem step8 {l : ℕ} (start : Derives (l+1) 3061 0 288230376151711744 {13,43,127,151,751,1951,3061}) :
    Derives l 4831 0 9223372036854775808 {13,43,127,751,1951,3061,4831} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,43,127,151,751,1951,3061}:Finset ℕ),f)) ≤ 288230376151711744) stop)
  have tail (small : z ≤ 6007) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 6007) : (2/(71551-1):ℚ) + (2/(6007-1):ℚ) + (2/(15607-1):ℚ) + (2/(6121-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,127,151,751,1951,3061}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h43 := cn 43 (by decide)
    have h127 := cn 127 (by decide)
    have h151 := cn 151 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h3061 := cn 3061 (by decide)
    have a71551 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=71551) (U:={13,43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p71551 (Or.inr ⟨13,by decide⟩)
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    have a15607 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=15607) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15607 (Or.inr ⟨1951,by decide⟩)
    have a6121 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=6121) (U:={3061})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6121 (Or.inr ⟨3061,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a71551 a6007 a15607 a6121 ⊢
    <;> linarith only [rn,h13,h43,h127,h151,h751,h1951,h3061,a71551,a6007,a15607,a6121]
  have cut : 6007 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=5) (j:=0) (p:=4831) (U:={151}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p4831 (by decide)
  rw [show ({13,43,127,751,1951,3061,4831}:Finset ℕ) = insert 4831 (({13,43,127,151,751,1951,3061}:Finset ℕ) \ ({151}:Finset ℕ)) by decide]
  exact out

private theorem step9 {l : ℕ} (start : Derives (l+1) 4831 0 9223372036854775808 {13,43,127,751,1951,3061,4831}) :
    Derives l 5503 0 1180591620717411303424 {13,127,751,1951,3061,4831,5503} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,43,127,751,1951,3061,4831}:Finset ℕ),f)) ≤ 9223372036854775808) stop)
  have tail (small : z ≤ 8191) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 8191) : (2/(71551-1):ℚ) + (2/(190753-1):ℚ) + (2/(15607-1):ℚ) + (2/(9661-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,127,751,1951,3061,4831}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h43 := cn 43 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h3061 := cn 3061 (by decide)
    have h4831 := cn 4831 (by decide)
    have a71551 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=71551) (U:={13,43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p71551 (Or.inr ⟨13,by decide⟩)
    have a190753 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=190753) (U:={127,751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p190753 (Or.inr ⟨127,by decide⟩)
    have a15607 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=15607) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15607 (Or.inr ⟨1951,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a71551 a190753 a15607 a9661 ⊢
    <;> linarith only [rn,h13,h43,h127,h751,h1951,h3061,h4831,a71551,a190753,a15607,a9661]
  have cut : 8191 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=7) (j:=0) (p:=5503) (U:={43}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p5503 (by decide)
  rw [show ({13,127,751,1951,3061,4831,5503}:Finset ℕ) = insert 5503 (({13,43,127,751,1951,3061,4831}:Finset ℕ) \ ({43}:Finset ℕ)) by decide]
  exact out

private theorem step10 {l : ℕ} (start : Derives (l+1) 5503 0 1180591620717411303424 {13,127,751,1951,3061,4831,5503}) :
    Derives l 6121 0 2361183241434822606848 {13,127,751,1951,4831,5503,6121} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,3061,4831,5503}:Finset ℕ),f)) ≤ 1180591620717411303424) stop)
  have tail (small : z ≤ 8191) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 8191) : (2/(190753-1):ℚ) + (2/(572311-1):ℚ) + (2/(15607-1):ℚ) + (2/(9661-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,3061,4831,5503}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h3061 := cn 3061 (by decide)
    have h4831 := cn 4831 (by decide)
    have h5503 := cn 5503 (by decide)
    have a190753 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=190753) (U:={127,751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p190753 (Or.inr ⟨127,by decide⟩)
    have a572311 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=572311) (U:={13,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p572311 (Or.inr ⟨13,by decide⟩)
    have a15607 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=15607) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15607 (Or.inr ⟨1951,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a190753 a572311 a15607 a9661 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h3061,h4831,h5503,a190753,a572311,a15607,a9661]
  have cut : 8191 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=6121) (U:={3061}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p6121 (by decide)
  rw [show ({13,127,751,1951,4831,5503,6121}:Finset ℕ) = insert 6121 (({13,127,751,1951,3061,4831,5503}:Finset ℕ) \ ({3061}:Finset ℕ)) by decide]
  exact out

private theorem step11 {l : ℕ} (start : Derives (l+1) 6121 0 2361183241434822606848 {13,127,751,1951,4831,5503,6121}) :
    Derives l 8191 0 19342813113834066795298816 {13,127,751,1951,4831,5503,6121,8191} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,4831,5503,6121}:Finset ℕ),f)) ≤ 2361183241434822606848) stop)
  have tail (small : z ≤ 12241) : (8/(3*((2:ℚ)^17-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=17) row (le_trans small (by decide +kernel)) p131071 (by decide +kernel)
  have charge (small : z ≤ 12241) : (2/(190753-1):ℚ) + (2/(572311-1):ℚ) + (2/(15607-1):ℚ) + (2/(154591-1):ℚ) + (2/(12241-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,4831,5503,6121}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h4831 := cn 4831 (by decide)
    have h5503 := cn 5503 (by decide)
    have h6121 := cn 6121 (by decide)
    have a190753 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=190753) (U:={127,751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p190753 (Or.inr ⟨127,by decide⟩)
    have a572311 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=572311) (U:={13,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p572311 (Or.inr ⟨13,by decide⟩)
    have a15607 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=15607) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15607 (Or.inr ⟨1951,by decide⟩)
    have a154591 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=154591) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p154591 (Or.inr ⟨4831,by decide⟩)
    have a12241 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=12241) (U:={6121})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p12241 (Or.inr ⟨6121,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a190753 a572311 a15607 a154591 a12241 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h4831,h5503,h6121,a190753,a572311,a15607,a154591,a12241]
  have cut : 12241 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=13) (j:=0) (p:=8191) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p8191 (by decide)
  rw [show ({13,127,751,1951,4831,5503,6121,8191}:Finset ℕ) = insert 8191 (({13,127,751,1951,4831,5503,6121}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
  exact out

private theorem step12 {l : ℕ} (start : Derives (l+1) 8191 0 19342813113834066795298816 {13,127,751,1951,4831,5503,6121,8191}) :
    Derives l 12241 0 38685626227668133590597632 {13,127,751,1951,4831,5503,8191,12241} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,4831,5503,6121,8191}:Finset ℕ),f)) ≤ 19342813113834066795298816) stop)
  have tail (small : z ≤ 16381) : (8/(3*((2:ℚ)^17-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=17) row (le_trans small (by decide +kernel)) p131071 (by decide +kernel)
  have charge (small : z ≤ 16381) : (2/(190753-1):ℚ) + (2/(572311-1):ℚ) + (2/(249727-1):ℚ) + (2/(154591-1):ℚ) + (2/(783487-1):ℚ) + (2/(16381-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,4831,5503,6121,8191}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h4831 := cn 4831 (by decide)
    have h5503 := cn 5503 (by decide)
    have h6121 := cn 6121 (by decide)
    have h8191 := cn 8191 (by decide)
    have a190753 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=190753) (U:={127,751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p190753 (Or.inr ⟨127,by decide⟩)
    have a572311 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=572311) (U:={13,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p572311 (Or.inr ⟨13,by decide⟩)
    have a249727 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=249727) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p249727 (Or.inr ⟨1951,by decide⟩)
    have a154591 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=154591) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p154591 (Or.inr ⟨4831,by decide⟩)
    have a783487 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=783487) (U:={6121})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p783487 (Or.inr ⟨6121,by decide⟩)
    have a16381 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=16381) (U:={8191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16381 (Or.inr ⟨8191,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a190753 a572311 a249727 a154591 a783487 a16381 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h4831,h5503,h6121,h8191,a190753,a572311,a249727,a154591,a783487,a16381]
  have cut : 16381 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=12241) (U:={6121}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p12241 (by decide)
  rw [show ({13,127,751,1951,4831,5503,8191,12241}:Finset ℕ) = insert 12241 (({13,127,751,1951,4831,5503,6121,8191}:Finset ℕ) \ ({6121}:Finset ℕ)) by decide]
  exact out

private theorem step13 {l : ℕ} (start : Derives (l+1) 12241 0 38685626227668133590597632 {13,127,751,1951,4831,5503,8191,12241}) :
    Derives l 16381 0 77371252455336267181195264 {13,127,751,1951,4831,5503,12241,16381} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,4831,5503,8191,12241}:Finset ℕ),f)) ≤ 38685626227668133590597632) stop)
  have tail (small : z ≤ 97927) : (8/(3*((2:ℚ)^17-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=17) row (le_trans small (by decide +kernel)) p131071 (by decide +kernel)
  have charge (small : z ≤ 97927) : (2/(190753-1):ℚ) + (2/(572311-1):ℚ) + (2/(249727-1):ℚ) + (2/(154591-1):ℚ) + (2/(262111-1):ℚ) + (2/(97927-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,4831,5503,8191,12241}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h4831 := cn 4831 (by decide)
    have h5503 := cn 5503 (by decide)
    have h8191 := cn 8191 (by decide)
    have h12241 := cn 12241 (by decide)
    have a190753 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=190753) (U:={127,751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p190753 (Or.inr ⟨127,by decide⟩)
    have a572311 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=572311) (U:={13,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p572311 (Or.inr ⟨13,by decide⟩)
    have a249727 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=249727) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p249727 (Or.inr ⟨1951,by decide⟩)
    have a154591 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=154591) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p154591 (Or.inr ⟨4831,by decide⟩)
    have a262111 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=262111) (U:={8191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p262111 (Or.inr ⟨8191,by decide⟩)
    have a97927 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=97927) (U:={12241})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p97927 (Or.inr ⟨12241,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a190753 a572311 a249727 a154591 a262111 a97927 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h4831,h5503,h8191,h12241,a190753,a572311,a249727,a154591,a262111,a97927]
  have cut : 97927 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=16381) (U:={8191}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p16381 (by decide)
  rw [show ({13,127,751,1951,4831,5503,12241,16381}:Finset ℕ) = insert 16381 (({13,127,751,1951,4831,5503,8191,12241}:Finset ℕ) \ ({8191}:Finset ℕ)) by decide]
  exact out

private theorem step14 {l : ℕ} (start : Derives (l+1) 16381 0 77371252455336267181195264 {13,127,751,1951,4831,5503,12241,16381}) :
    Derives l 131071 0 10141204801825835211973625643008 {13,127,751,1951,4831,5503,12241,16381,131071} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,4831,5503,12241,16381}:Finset ℕ),f)) ≤ 77371252455336267181195264) stop)
  have tail (small : z ≤ 249727) : (8/(3*((2:ℚ)^19-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=19) row (le_trans small (by decide +kernel)) p524287 (by decide +kernel)
  have charge (small : z ≤ 249727) : (2/(572311-1):ℚ) + (2/(19633183-1):ℚ) + (2/(6152191-1):ℚ) + (2/(249727-1):ℚ) + (2/(391711-1):ℚ) + (2/(33548287-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,4831,5503,12241,16381}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h4831 := cn 4831 (by decide)
    have h5503 := cn 5503 (by decide)
    have h12241 := cn 12241 (by decide)
    have h16381 := cn 16381 (by decide)
    have a572311 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=572311) (U:={13,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p572311 (Or.inr ⟨13,by decide⟩)
    have a19633183 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=19633183) (U:={127,4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p19633183 (Or.inr ⟨127,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a249727 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=249727) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p249727 (Or.inr ⟨1951,by decide⟩)
    have a391711 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=391711) (U:={12241})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p391711 (Or.inr ⟨12241,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a572311 a19633183 a6152191 a249727 a391711 a33548287 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h4831,h5503,h12241,h16381,a572311,a19633183,a6152191,a249727,a391711,a33548287]
  have cut : 249727 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=17) (j:=0) (p:=131071) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p131071 (by decide)
  rw [show ({13,127,751,1951,4831,5503,12241,16381,131071}:Finset ℕ) = insert 131071 (({13,127,751,1951,4831,5503,12241,16381}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
  exact out

private theorem step15 {l : ℕ} (start : Derives (l+1) 131071 0 10141204801825835211973625643008 {13,127,751,1951,4831,5503,12241,16381,131071}) :
    Derives l 154591 0 324518553658426726783156020576256 {13,127,751,1951,5503,12241,16381,131071,154591} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,4831,5503,12241,16381,131071}:Finset ℕ),f)) ≤ 10141204801825835211973625643008) stop)
  have tail (small : z ≤ 391711) : (8/(3*((2:ℚ)^19-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=19) row (le_trans small (by decide +kernel)) p524287 (by decide +kernel)
  have charge (small : z ≤ 391711) : (2/(572311-1):ℚ) + (2/(19633183-1):ℚ) + (2/(6152191-1):ℚ) + (2/(3995647-1):ℚ) + (2/(391711-1):ℚ) + (2/(33548287-1):ℚ) + (2/(4194271-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,4831,5503,12241,16381,131071}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h4831 := cn 4831 (by decide)
    have h5503 := cn 5503 (by decide)
    have h12241 := cn 12241 (by decide)
    have h16381 := cn 16381 (by decide)
    have h131071 := cn 131071 (by decide)
    have a572311 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=572311) (U:={13,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p572311 (Or.inr ⟨13,by decide⟩)
    have a19633183 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=19633183) (U:={127,4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p19633183 (Or.inr ⟨127,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a3995647 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=3995647) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p3995647 (Or.inr ⟨1951,by decide⟩)
    have a391711 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=391711) (U:={12241})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p391711 (Or.inr ⟨12241,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a4194271 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4194271) (U:={131071})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4194271 (Or.inr ⟨131071,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a572311 a19633183 a6152191 a3995647 a391711 a33548287 a4194271 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h4831,h5503,h12241,h16381,h131071,a572311,a19633183,a6152191,a3995647,a391711,a33548287,a4194271]
  have cut : 391711 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=5) (j:=0) (p:=154591) (U:={4831}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p154591 (by decide)
  rw [show ({13,127,751,1951,5503,12241,16381,131071,154591}:Finset ℕ) = insert 154591 (({13,127,751,1951,4831,5503,12241,16381,131071}:Finset ℕ) \ ({4831}:Finset ℕ)) by decide]
  exact out

private theorem step16 {l : ℕ} (start : Derives (l+1) 154591 0 324518553658426726783156020576256 {13,127,751,1951,5503,12241,16381,131071,154591}) :
    Derives l 391711 0 10384593717069655257060992658440192 {13,127,751,1951,5503,16381,131071,154591,391711} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,5503,12241,16381,131071,154591}:Finset ℕ),f)) ≤ 324518553658426726783156020576256) stop)
  have tail (small : z ≤ 524287) : (8/(3*((2:ℚ)^19-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=19) row (le_trans small (by decide +kernel)) p524287 (by decide +kernel)
  have charge (small : z ≤ 524287) : (2/(572311-1):ℚ) + (2/(6152191-1):ℚ) + (2/(3995647-1):ℚ) + (2/(1566847-1):ℚ) + (2/(33548287-1):ℚ) + (2/(4194271-1):ℚ) + (2/(1236727-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,5503,12241,16381,131071,154591}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h5503 := cn 5503 (by decide)
    have h12241 := cn 12241 (by decide)
    have h16381 := cn 16381 (by decide)
    have h131071 := cn 131071 (by decide)
    have h154591 := cn 154591 (by decide)
    have a572311 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=572311) (U:={13,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p572311 (Or.inr ⟨13,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a3995647 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=3995647) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p3995647 (Or.inr ⟨1951,by decide⟩)
    have a1566847 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=1566847) (U:={12241})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1566847 (Or.inr ⟨12241,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a4194271 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4194271) (U:={131071})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4194271 (Or.inr ⟨131071,by decide⟩)
    have a1236727 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1236727) (U:={154591})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1236727 (Or.inr ⟨154591,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a572311 a6152191 a3995647 a1566847 a33548287 a4194271 a1236727 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h5503,h12241,h16381,h131071,h154591,a572311,a6152191,a3995647,a1566847,a33548287,a4194271,a1236727]
  have cut : 524287 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=5) (j:=0) (p:=391711) (U:={12241}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p391711 (by decide)
  rw [show ({13,127,751,1951,5503,16381,131071,154591,391711}:Finset ℕ) = insert 391711 (({13,127,751,1951,5503,12241,16381,131071,154591}:Finset ℕ) \ ({12241}:Finset ℕ)) by decide]
  exact out

private theorem step17 {l : ℕ} (start : Derives (l+1) 391711 0 10384593717069655257060992658440192 {13,127,751,1951,5503,16381,131071,154591,391711}) :
    Derives l 524287 0 5444517870735015415413993718908291383296 {13,127,751,1951,5503,16381,131071,154591,391711,524287} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,5503,16381,131071,154591,391711}:Finset ℕ),f)) ≤ 10384593717069655257060992658440192) stop)
  have tail (small : z ≤ 783421) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 783421) : (2/(1397761-1):ℚ) + (2/(109051903-1):ℚ) + (2/(6152191-1):ℚ) + (2/(3995647-1):ℚ) + (2/(33548287-1):ℚ) + (2/(4194271-1):ℚ) + (2/(1236727-1):ℚ) + (2/(783421-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,5503,16381,131071,154591,391711}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h5503 := cn 5503 (by decide)
    have h16381 := cn 16381 (by decide)
    have h131071 := cn 131071 (by decide)
    have h154591 := cn 154591 (by decide)
    have h391711 := cn 391711 (by decide)
    have a1397761 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=1397761) (U:={127,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1397761 (Or.inr ⟨127,by decide⟩)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a3995647 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=3995647) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p3995647 (Or.inr ⟨1951,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a4194271 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4194271) (U:={131071})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4194271 (Or.inr ⟨131071,by decide⟩)
    have a1236727 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1236727) (U:={154591})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1236727 (Or.inr ⟨154591,by decide⟩)
    have a783421 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=783421) (U:={391711})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p783421 (Or.inr ⟨391711,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1397761 a109051903 a6152191 a3995647 a33548287 a4194271 a1236727 a783421 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h5503,h16381,h131071,h154591,h391711,a1397761,a109051903,a6152191,a3995647,a33548287,a4194271,a1236727,a783421]
  have cut : 783421 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=19) (j:=0) (p:=524287) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p524287 (by decide)
  rw [show ({13,127,751,1951,5503,16381,131071,154591,391711,524287}:Finset ℕ) = insert 524287 (({13,127,751,1951,5503,16381,131071,154591,391711}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
  exact out

private theorem step18 {l : ℕ} (start : Derives (l+1) 524287 0 5444517870735015415413993718908291383296 {13,127,751,1951,5503,16381,131071,154591,391711,524287}) :
    Derives l 783421 0 10889035741470030830827987437816582766592 {13,127,751,1951,5503,16381,131071,154591,524287,783421} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,5503,16381,131071,154591,391711,524287}:Finset ℕ),f)) ≤ 5444517870735015415413993718908291383296) stop)
  have tail (small : z ≤ 1236727) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 1236727) : (2/(1397761-1):ℚ) + (2/(109051903-1):ℚ) + (2/(6152191-1):ℚ) + (2/(3995647-1):ℚ) + (2/(33548287-1):ℚ) + (2/(4194271-1):ℚ) + (2/(1236727-1):ℚ) + (2/(16777183-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,5503,16381,131071,154591,391711,524287}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h5503 := cn 5503 (by decide)
    have h16381 := cn 16381 (by decide)
    have h131071 := cn 131071 (by decide)
    have h154591 := cn 154591 (by decide)
    have h391711 := cn 391711 (by decide)
    have h524287 := cn 524287 (by decide)
    have a1397761 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=1397761) (U:={127,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1397761 (Or.inr ⟨127,by decide⟩)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a3995647 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=3995647) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p3995647 (Or.inr ⟨1951,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a4194271 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4194271) (U:={131071})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4194271 (Or.inr ⟨131071,by decide⟩)
    have a1236727 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1236727) (U:={154591})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1236727 (Or.inr ⟨154591,by decide⟩)
    have a16777183 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=16777183) (U:={524287})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16777183 (Or.inr ⟨524287,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1397761 a109051903 a6152191 a3995647 a33548287 a4194271 a1236727 a16777183 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h5503,h16381,h131071,h154591,h391711,h524287,a1397761,a109051903,a6152191,a3995647,a33548287,a4194271,a1236727,a16777183]
  have cut : 1236727 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=783421) (U:={391711}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p783421 (by decide)
  rw [show ({13,127,751,1951,5503,16381,131071,154591,524287,783421}:Finset ℕ) = insert 783421 (({13,127,751,1951,5503,16381,131071,154591,391711,524287}:Finset ℕ) \ ({391711}:Finset ℕ)) by decide]
  exact out

private theorem step19 {l : ℕ} (start : Derives (l+1) 783421 0 10889035741470030830827987437816582766592 {13,127,751,1951,5503,16381,131071,154591,524287,783421}) :
    Derives l 1236727 0 87112285931760246646623899502532662132736 {13,127,751,1951,5503,16381,131071,524287,783421,1236727} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,5503,16381,131071,154591,524287,783421}:Finset ℕ),f)) ≤ 10889035741470030830827987437816582766592) stop)
  have tail (small : z ≤ 2289247) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 2289247) : (2/(2289247-1):ℚ) + (2/(6152191-1):ℚ) + (2/(3995647-1):ℚ) + (2/(33548287-1):ℚ) + (2/(4194271-1):ℚ) + (2/(16777183-1):ℚ) + (2/(6267367-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,5503,16381,131071,154591,524287,783421}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h5503 := cn 5503 (by decide)
    have h16381 := cn 16381 (by decide)
    have h131071 := cn 131071 (by decide)
    have h154591 := cn 154591 (by decide)
    have h524287 := cn 524287 (by decide)
    have h783421 := cn 783421 (by decide)
    have a2289247 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=2289247) (U:={13,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p2289247 (Or.inr ⟨13,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a3995647 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=3995647) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p3995647 (Or.inr ⟨1951,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a4194271 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4194271) (U:={131071})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4194271 (Or.inr ⟨131071,by decide⟩)
    have a16777183 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=16777183) (U:={524287})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16777183 (Or.inr ⟨524287,by decide⟩)
    have a6267367 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6267367) (U:={783421})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6267367 (Or.inr ⟨783421,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a2289247 a6152191 a3995647 a33548287 a4194271 a16777183 a6267367 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h5503,h16381,h131071,h154591,h524287,h783421,a2289247,a6152191,a3995647,a33548287,a4194271,a16777183,a6267367]
  have cut : 2289247 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=3) (j:=0) (p:=1236727) (U:={154591}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p1236727 (by decide)
  rw [show ({13,127,751,1951,5503,16381,131071,524287,783421,1236727}:Finset ℕ) = insert 1236727 (({13,127,751,1951,5503,16381,131071,154591,524287,783421}:Finset ℕ) \ ({154591}:Finset ℕ)) by decide]
  exact out

private theorem step20 {l : ℕ} (start : Derives (l+1) 1236727 0 87112285931760246646623899502532662132736 {13,127,751,1951,5503,16381,131071,524287,783421,1236727}) :
    Derives l 1397761 0 174224571863520493293247799005065324265472 {13,751,1951,16381,131071,524287,783421,1236727,1397761} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,127,751,1951,5503,16381,131071,524287,783421,1236727}:Finset ℕ),f)) ≤ 87112285931760246646623899502532662132736) stop)
  have tail (small : z ≤ 3995647) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 3995647) : (2/(314128657-1):ℚ) + (2/(109051903-1):ℚ) + (2/(6152191-1):ℚ) + (2/(3995647-1):ℚ) + (2/(33548287-1):ℚ) + (2/(4194271-1):ℚ) + (2/(16777183-1):ℚ) + (2/(6267367-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,127,751,1951,5503,16381,131071,524287,783421,1236727}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h127 := cn 127 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h5503 := cn 5503 (by decide)
    have h16381 := cn 16381 (by decide)
    have h131071 := cn 131071 (by decide)
    have h524287 := cn 524287 (by decide)
    have h783421 := cn 783421 (by decide)
    have h1236727 := cn 1236727 (by decide)
    have a314128657 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=314128657) (U:={127,1236727})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p314128657 (Or.inr ⟨127,by decide⟩)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a3995647 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=3995647) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p3995647 (Or.inr ⟨1951,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a4194271 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4194271) (U:={131071})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4194271 (Or.inr ⟨131071,by decide⟩)
    have a16777183 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=16777183) (U:={524287})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16777183 (Or.inr ⟨524287,by decide⟩)
    have a6267367 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6267367) (U:={783421})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6267367 (Or.inr ⟨783421,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a314128657 a109051903 a6152191 a3995647 a33548287 a4194271 a16777183 a6267367 ⊢
    <;> linarith only [rn,h13,h127,h751,h1951,h5503,h16381,h131071,h524287,h783421,h1236727,a314128657,a109051903,a6152191,a3995647,a33548287,a4194271,a16777183,a6267367]
  have cut : 3995647 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=1397761) (U:={127,5503}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p1397761 (by decide)
  rw [show ({13,751,1951,16381,131071,524287,783421,1236727,1397761}:Finset ℕ) = insert 1397761 (({13,127,751,1951,5503,16381,131071,524287,783421,1236727}:Finset ℕ) \ ({127,5503}:Finset ℕ)) by decide]
  exact out

private theorem step21 {l : ℕ} (start : Derives (l+1) 1397761 0 174224571863520493293247799005065324265472 {13,751,1951,16381,131071,524287,783421,1236727,1397761}) :
    Derives l 2473453 0 348449143727040986586495598010130648530944 {13,751,1951,16381,131071,524287,783421,1397761,2473453} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,751,1951,16381,131071,524287,783421,1236727,1397761}:Finset ℕ),f)) ≤ 174224571863520493293247799005065324265472) stop)
  have tail (small : z ≤ 4194271) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 4194271) : (2/(109051903-1):ℚ) + (2/(6152191-1):ℚ) + (2/(255721471-1):ℚ) + (2/(33548287-1):ℚ) + (2/(4194271-1):ℚ) + (2/(16777183-1):ℚ) + (2/(6267367-1):ℚ) + (2/(44728351-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,751,1951,16381,131071,524287,783421,1236727,1397761}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h131071 := cn 131071 (by decide)
    have h524287 := cn 524287 (by decide)
    have h783421 := cn 783421 (by decide)
    have h1236727 := cn 1236727 (by decide)
    have h1397761 := cn 1397761 (by decide)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a255721471 := ForcedPrice.horizonFree (k:=17) (j:=0) (q:=255721471) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p255721471 (Or.inr ⟨1951,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a4194271 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4194271) (U:={131071})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4194271 (Or.inr ⟨131071,by decide⟩)
    have a16777183 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=16777183) (U:={524287})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16777183 (Or.inr ⟨524287,by decide⟩)
    have a6267367 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6267367) (U:={783421})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6267367 (Or.inr ⟨783421,by decide⟩)
    have a44728351 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=44728351) (U:={1397761})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p44728351 (Or.inr ⟨1397761,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a109051903 a6152191 a255721471 a33548287 a4194271 a16777183 a6267367 a44728351 ⊢
    <;> linarith only [rn,h13,h751,h1951,h16381,h131071,h524287,h783421,h1236727,h1397761,a109051903,a6152191,a255721471,a33548287,a4194271,a16777183,a6267367,a44728351]
  have cut : 4194271 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=2473453) (U:={1236727}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p2473453 (by decide)
  rw [show ({13,751,1951,16381,131071,524287,783421,1397761,2473453}:Finset ℕ) = insert 2473453 (({13,751,1951,16381,131071,524287,783421,1236727,1397761}:Finset ℕ) \ ({1236727}:Finset ℕ)) by decide]
  exact out

private theorem step22 {l : ℕ} (start : Derives (l+1) 2473453 0 348449143727040986586495598010130648530944 {13,751,1951,16381,131071,524287,783421,1397761,2473453}) :
    Derives l 4194271 0 11150372599265311570767859136324180752990208 {13,751,1951,16381,524287,783421,1397761,2473453,4194271} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,751,1951,16381,131071,524287,783421,1397761,2473453}:Finset ℕ),f)) ≤ 348449143727040986586495598010130648530944) stop)
  have tail (small : z ≤ 6267367) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 6267367) : (2/(11721607-1):ℚ) + (2/(13631383-1):ℚ) + (2/(33548287-1):ℚ) + (2/(16777183-1):ℚ) + (2/(6267367-1):ℚ) + (2/(44728351-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,751,1951,16381,131071,524287,783421,1397761,2473453}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h131071 := cn 131071 (by decide)
    have h524287 := cn 524287 (by decide)
    have h783421 := cn 783421 (by decide)
    have h1397761 := cn 1397761 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have a11721607 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=11721607) (U:={751,1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p11721607 (Or.inr ⟨751,by decide⟩)
    have a13631383 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=13631383) (U:={13,131071})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p13631383 (Or.inr ⟨13,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a16777183 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=16777183) (U:={524287})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16777183 (Or.inr ⟨524287,by decide⟩)
    have a6267367 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6267367) (U:={783421})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6267367 (Or.inr ⟨783421,by decide⟩)
    have a44728351 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=44728351) (U:={1397761})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p44728351 (Or.inr ⟨1397761,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a11721607 a13631383 a33548287 a16777183 a6267367 a44728351 ⊢
    <;> linarith only [rn,h13,h751,h1951,h16381,h131071,h524287,h783421,h1397761,h2473453,a11721607,a13631383,a33548287,a16777183,a6267367,a44728351]
  have cut : 6267367 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=5) (j:=0) (p:=4194271) (U:={131071}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p4194271 (by decide)
  rw [show ({13,751,1951,16381,524287,783421,1397761,2473453,4194271}:Finset ℕ) = insert 4194271 (({13,751,1951,16381,131071,524287,783421,1397761,2473453}:Finset ℕ) \ ({131071}:Finset ℕ)) by decide]
  exact out

private theorem step23 {l : ℕ} (start : Derives (l+1) 4194271 0 11150372599265311570767859136324180752990208 {13,751,1951,16381,524287,783421,1397761,2473453,4194271}) :
    Derives l 6152191 0 91343852333181432387730302044767688728495783936 {13,1951,16381,524287,783421,1397761,2473453,4194271,6152191} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,751,1951,16381,524287,783421,1397761,2473453,4194271}:Finset ℕ),f)) ≤ 11150372599265311570767859136324180752990208) stop)
  have tail (small : z ≤ 11721607) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 11721607) : (2/(11721607-1):ℚ) + (2/(109051903-1):ℚ) + (2/(33548287-1):ℚ) + (2/(16777183-1):ℚ) + (2/(44728351-1):ℚ) + (2/(33554167-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,751,1951,16381,524287,783421,1397761,2473453,4194271}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h751 := cn 751 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h524287 := cn 524287 (by decide)
    have h783421 := cn 783421 (by decide)
    have h1397761 := cn 1397761 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have h4194271 := cn 4194271 (by decide)
    have a11721607 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=11721607) (U:={751,1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p11721607 (Or.inr ⟨751,by decide⟩)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a16777183 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=16777183) (U:={524287})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16777183 (Or.inr ⟨524287,by decide⟩)
    have a44728351 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=44728351) (U:={1397761})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p44728351 (Or.inr ⟨1397761,by decide⟩)
    have a33554167 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=33554167) (U:={4194271})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33554167 (Or.inr ⟨4194271,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a11721607 a109051903 a33548287 a16777183 a44728351 a33554167 ⊢
    <;> linarith only [rn,h13,h751,h1951,h16381,h524287,h783421,h1397761,h2473453,h4194271,a11721607,a109051903,a33548287,a16777183,a44728351,a33554167]
  have cut : 11721607 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=13) (j:=0) (p:=6152191) (U:={751}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p6152191 (by decide)
  rw [show ({13,1951,16381,524287,783421,1397761,2473453,4194271,6152191}:Finset ℕ) = insert 6152191 (({13,751,1951,16381,524287,783421,1397761,2473453,4194271}:Finset ℕ) \ ({751}:Finset ℕ)) by decide]
  exact out

private theorem step24 {l : ℕ} (start : Derives (l+1) 6152191 0 91343852333181432387730302044767688728495783936 {13,1951,16381,524287,783421,1397761,2473453,4194271,6152191}) :
    Derives l 6267367 0 730750818665451459101842416358141509827966271488 {13,1951,16381,524287,1397761,2473453,4194271,6152191,6267367} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,1951,16381,524287,783421,1397761,2473453,4194271,6152191}:Finset ℕ),f)) ≤ 91343852333181432387730302044767688728495783936) stop)
  have tail (small : z ≤ 16777183) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 16777183) : (2/(109051903-1):ℚ) + (2/(255721471-1):ℚ) + (2/(33548287-1):ℚ) + (2/(16777183-1):ℚ) + (2/(44728351-1):ℚ) + (2/(33554167-1):ℚ) + (2/(49217527-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,1951,16381,524287,783421,1397761,2473453,4194271,6152191}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h524287 := cn 524287 (by decide)
    have h783421 := cn 783421 (by decide)
    have h1397761 := cn 1397761 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have h4194271 := cn 4194271 (by decide)
    have h6152191 := cn 6152191 (by decide)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a255721471 := ForcedPrice.horizonFree (k:=17) (j:=0) (q:=255721471) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p255721471 (Or.inr ⟨1951,by decide⟩)
    have a33548287 := ForcedPrice.horizonFree (k:=11) (j:=0) (q:=33548287) (U:={16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33548287 (Or.inr ⟨16381,by decide⟩)
    have a16777183 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=16777183) (U:={524287})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16777183 (Or.inr ⟨524287,by decide⟩)
    have a44728351 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=44728351) (U:={1397761})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p44728351 (Or.inr ⟨1397761,by decide⟩)
    have a33554167 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=33554167) (U:={4194271})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33554167 (Or.inr ⟨4194271,by decide⟩)
    have a49217527 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=49217527) (U:={6152191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p49217527 (Or.inr ⟨6152191,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a109051903 a255721471 a33548287 a16777183 a44728351 a33554167 a49217527 ⊢
    <;> linarith only [rn,h13,h1951,h16381,h524287,h783421,h1397761,h2473453,h4194271,h6152191,a109051903,a255721471,a33548287,a16777183,a44728351,a33554167,a49217527]
  have cut : 16777183 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=3) (j:=0) (p:=6267367) (U:={783421}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p6267367 (by decide)
  rw [show ({13,1951,16381,524287,1397761,2473453,4194271,6152191,6267367}:Finset ℕ) = insert 6267367 (({13,1951,16381,524287,783421,1397761,2473453,4194271,6152191}:Finset ℕ) \ ({783421}:Finset ℕ)) by decide]
  exact out

private theorem step25 {l : ℕ} (start : Derives (l+1) 6267367 0 730750818665451459101842416358141509827966271488 {13,1951,16381,524287,1397761,2473453,4194271,6152191,6267367}) :
    Derives l 16777183 0 23384026197294446691258957323460528314494920687616 {13,1951,16381,1397761,2473453,4194271,6152191,6267367,16777183} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,1951,16381,524287,1397761,2473453,4194271,6152191,6267367}:Finset ℕ),f)) ≤ 730750818665451459101842416358141509827966271488) stop)
  have tail (small : z ≤ 33554167) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 33554167) : (2/(63918661-1):ℚ) + (2/(109051903-1):ℚ) + (2/(44728351-1):ℚ) + (2/(33554167-1):ℚ) + (2/(49217527-1):ℚ) + (2/(200555743-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,1951,16381,524287,1397761,2473453,4194271,6152191,6267367}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h524287 := cn 524287 (by decide)
    have h1397761 := cn 1397761 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have h4194271 := cn 4194271 (by decide)
    have h6152191 := cn 6152191 (by decide)
    have h6267367 := cn 6267367 (by decide)
    have a63918661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=63918661) (U:={1951,16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p63918661 (Or.inr ⟨1951,by decide⟩)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a44728351 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=44728351) (U:={1397761})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p44728351 (Or.inr ⟨1397761,by decide⟩)
    have a33554167 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=33554167) (U:={4194271})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p33554167 (Or.inr ⟨4194271,by decide⟩)
    have a49217527 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=49217527) (U:={6152191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p49217527 (Or.inr ⟨6152191,by decide⟩)
    have a200555743 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=200555743) (U:={6267367})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p200555743 (Or.inr ⟨6267367,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a63918661 a109051903 a44728351 a33554167 a49217527 a200555743 ⊢
    <;> linarith only [rn,h13,h1951,h16381,h524287,h1397761,h2473453,h4194271,h6152191,h6267367,a63918661,a109051903,a44728351,a33554167,a49217527,a200555743]
  have cut : 33554167 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=5) (j:=0) (p:=16777183) (U:={524287}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p16777183 (by decide)
  rw [show ({13,1951,16381,1397761,2473453,4194271,6152191,6267367,16777183}:Finset ℕ) = insert 16777183 (({13,1951,16381,524287,1397761,2473453,4194271,6152191,6267367}:Finset ℕ) \ ({524287}:Finset ℕ)) by decide]
  exact out

private theorem step26 {l : ℕ} (start : Derives (l+1) 16777183 0 23384026197294446691258957323460528314494920687616 {13,1951,16381,1397761,2473453,4194271,6152191,6267367,16777183}) :
    Derives l 33554167 0 187072209578355573530071658587684226515959365500928 {13,1951,16381,1397761,2473453,6152191,6267367,16777183,33554167} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,1951,16381,1397761,2473453,4194271,6152191,6267367,16777183}:Finset ℕ),f)) ≤ 23384026197294446691258957323460528314494920687616) stop)
  have tail (small : z ≤ 49217527) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 49217527) : (2/(63918661-1):ℚ) + (2/(109051903-1):ℚ) + (2/(49217527-1):ℚ) + (2/(200555743-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,1951,16381,1397761,2473453,4194271,6152191,6267367,16777183}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h1397761 := cn 1397761 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have h4194271 := cn 4194271 (by decide)
    have h6152191 := cn 6152191 (by decide)
    have h6267367 := cn 6267367 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have a63918661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=63918661) (U:={1951,16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p63918661 (Or.inr ⟨1951,by decide⟩)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a49217527 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=49217527) (U:={6152191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p49217527 (Or.inr ⟨6152191,by decide⟩)
    have a200555743 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=200555743) (U:={6267367})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p200555743 (Or.inr ⟨6267367,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a63918661 a109051903 a49217527 a200555743 ⊢
    <;> linarith only [rn,h13,h1951,h16381,h1397761,h2473453,h4194271,h6152191,h6267367,h16777183,a63918661,a109051903,a49217527,a200555743]
  have cut : 49217527 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=3) (j:=0) (p:=33554167) (U:={4194271}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p33554167 (by decide)
  rw [show ({13,1951,16381,1397761,2473453,6152191,6267367,16777183,33554167}:Finset ℕ) = insert 33554167 (({13,1951,16381,1397761,2473453,4194271,6152191,6267367,16777183}:Finset ℕ) \ ({4194271}:Finset ℕ)) by decide]
  exact out

private theorem step27 {l : ℕ} (start : Derives (l+1) 33554167 0 187072209578355573530071658587684226515959365500928 {13,1951,16381,1397761,2473453,6152191,6267367,16777183,33554167}) :
    Derives l 44728351 0 5986310706507378352962293074805895248510699696029696 {13,1951,16381,2473453,6152191,6267367,16777183,33554167,44728351} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,1951,16381,1397761,2473453,6152191,6267367,16777183,33554167}:Finset ℕ),f)) ≤ 187072209578355573530071658587684226515959365500928) stop)
  have tail (small : z ≤ 63918661) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 63918661) : (2/(63918661-1):ℚ) + (2/(109051903-1):ℚ) + (2/(196870111-1):ℚ) + (2/(200555743-1):ℚ) + (2/(1073733343-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,1951,16381,1397761,2473453,6152191,6267367,16777183,33554167}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h1397761 := cn 1397761 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have h6152191 := cn 6152191 (by decide)
    have h6267367 := cn 6267367 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h33554167 := cn 33554167 (by decide)
    have a63918661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=63918661) (U:={1951,16381})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p63918661 (Or.inr ⟨1951,by decide⟩)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a196870111 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=196870111) (U:={6152191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p196870111 (Or.inr ⟨6152191,by decide⟩)
    have a200555743 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=200555743) (U:={6267367})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p200555743 (Or.inr ⟨6267367,by decide⟩)
    have a1073733343 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1073733343) (U:={33554167})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1073733343 (Or.inr ⟨33554167,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a63918661 a109051903 a196870111 a200555743 a1073733343 ⊢
    <;> linarith only [rn,h13,h1951,h16381,h1397761,h2473453,h6152191,h6267367,h16777183,h33554167,a63918661,a109051903,a196870111,a200555743,a1073733343]
  have cut : 63918661 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=5) (j:=0) (p:=44728351) (U:={1397761}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p44728351 (by decide)
  rw [show ({13,1951,16381,2473453,6152191,6267367,16777183,33554167,44728351}:Finset ℕ) = insert 44728351 (({13,1951,16381,1397761,2473453,6152191,6267367,16777183,33554167}:Finset ℕ) \ ({1397761}:Finset ℕ)) by decide]
  exact out

private theorem step28 {l : ℕ} (start : Derives (l+1) 44728351 0 5986310706507378352962293074805895248510699696029696 {13,1951,16381,2473453,6152191,6267367,16777183,33554167,44728351}) :
    Derives l 49217527 0 47890485652059026823698344598447161988085597568237568 {13,1951,16381,2473453,6267367,16777183,33554167,44728351,49217527} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,1951,16381,2473453,6152191,6267367,16777183,33554167,44728351}:Finset ℕ),f)) ≤ 5986310706507378352962293074805895248510699696029696) stop)
  have tail (small : z ≤ 109051903) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 109051903) : (2/(109051903-1):ℚ) + (2/(255721471-1):ℚ) + (2/(196870111-1):ℚ) + (2/(200555743-1):ℚ) + (2/(1073733343-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,1951,16381,2473453,6152191,6267367,16777183,33554167,44728351}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have h6152191 := cn 6152191 (by decide)
    have h6267367 := cn 6267367 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h33554167 := cn 33554167 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have a109051903 := ForcedPrice.horizonFree (k:=23) (j:=0) (q:=109051903) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p109051903 (Or.inr ⟨13,by decide⟩)
    have a255721471 := ForcedPrice.horizonFree (k:=17) (j:=0) (q:=255721471) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p255721471 (Or.inr ⟨1951,by decide⟩)
    have a196870111 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=196870111) (U:={6152191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p196870111 (Or.inr ⟨6152191,by decide⟩)
    have a200555743 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=200555743) (U:={6267367})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p200555743 (Or.inr ⟨6267367,by decide⟩)
    have a1073733343 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1073733343) (U:={33554167})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1073733343 (Or.inr ⟨33554167,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a109051903 a255721471 a196870111 a200555743 a1073733343 ⊢
    <;> linarith only [rn,h13,h1951,h16381,h2473453,h6152191,h6267367,h16777183,h33554167,h44728351,a109051903,a255721471,a196870111,a200555743,a1073733343]
  have cut : 109051903 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=3) (j:=0) (p:=49217527) (U:={6152191}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p49217527 (by decide)
  rw [show ({13,1951,16381,2473453,6267367,16777183,33554167,44728351,49217527}:Finset ℕ) = insert 49217527 (({13,1951,16381,2473453,6152191,6267367,16777183,33554167,44728351}:Finset ℕ) \ ({6152191}:Finset ℕ)) by decide]
  exact out

private theorem step29 {l : ℕ} (start : Derives (l+1) 49217527 0 47890485652059026823698344598447161988085597568237568 {13,1951,16381,2473453,6267367,16777183,33554167,44728351,49217527}) :
    Derives l 200555743 0 1532495540865888858358347027150309183618739122183602176 {13,1951,16381,2473453,16777183,33554167,44728351,49217527,200555743} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,1951,16381,2473453,6267367,16777183,33554167,44728351,49217527}:Finset ℕ),f)) ≤ 47890485652059026823698344598447161988085597568237568) stop)
  have tail (small : z ≤ 200555743) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 200555743) : (2/(257239111-1):ℚ) + (2/(255721471-1):ℚ) + (2/(200555743-1):ℚ) + (2/(1073733343-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,1951,16381,2473453,6267367,16777183,33554167,44728351,49217527}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have h6267367 := cn 6267367 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h33554167 := cn 33554167 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have a257239111 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=257239111) (U:={13,2473453})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p257239111 (Or.inr ⟨13,by decide⟩)
    have a255721471 := ForcedPrice.horizonFree (k:=17) (j:=0) (q:=255721471) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p255721471 (Or.inr ⟨1951,by decide⟩)
    have a200555743 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=200555743) (U:={6267367})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p200555743 (Or.inr ⟨6267367,by decide⟩)
    have a1073733343 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1073733343) (U:={33554167})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1073733343 (Or.inr ⟨33554167,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a257239111 a255721471 a200555743 a1073733343 ⊢
    <;> linarith only [rn,h13,h1951,h16381,h2473453,h6267367,h16777183,h33554167,h44728351,h49217527,a257239111,a255721471,a200555743,a1073733343]
  have cut : 200555743 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=5) (j:=0) (p:=200555743) (U:={6267367}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p200555743 (by decide)
  rw [show ({13,1951,16381,2473453,16777183,33554167,44728351,49217527,200555743}:Finset ℕ) = insert 200555743 (({13,1951,16381,2473453,6267367,16777183,33554167,44728351,49217527}:Finset ℕ) \ ({6267367}:Finset ℕ)) by decide]
  exact out

private theorem step30 {l : ℕ} (start : Derives (l+1) 200555743 0 1532495540865888858358347027150309183618739122183602176 {13,1951,16381,2473453,16777183,33554167,44728351,49217527,200555743}) :
    Derives l 255721471 0 200867255532373784442745261542645325315275374222849104412672 {13,16381,2473453,16777183,33554167,44728351,49217527,200555743,255721471} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,1951,16381,2473453,16777183,33554167,44728351,49217527,200555743}:Finset ℕ),f)) ≤ 1532495540865888858358347027150309183618739122183602176) stop)
  have tail (small : z ≤ 255721471) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 255721471) : (2/(257239111-1):ℚ) + (2/(255721471-1):ℚ) + (2/(1073733343-1):ℚ) + (2/(1604445943-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,1951,16381,2473453,16777183,33554167,44728351,49217527,200555743}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h1951 := cn 1951 (by decide)
    have h16381 := cn 16381 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h33554167 := cn 33554167 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have h200555743 := cn 200555743 (by decide)
    have a257239111 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=257239111) (U:={13,2473453})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p257239111 (Or.inr ⟨13,by decide⟩)
    have a255721471 := ForcedPrice.horizonFree (k:=17) (j:=0) (q:=255721471) (U:={1951})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p255721471 (Or.inr ⟨1951,by decide⟩)
    have a1073733343 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1073733343) (U:={33554167})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1073733343 (Or.inr ⟨33554167,by decide⟩)
    have a1604445943 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1604445943) (U:={200555743})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1604445943 (Or.inr ⟨200555743,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a257239111 a255721471 a1073733343 a1604445943 ⊢
    <;> linarith only [rn,h13,h1951,h16381,h2473453,h16777183,h33554167,h44728351,h49217527,h200555743,a257239111,a255721471,a1073733343,a1604445943]
  have cut : 255721471 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=17) (j:=0) (p:=255721471) (U:={1951}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p255721471 (by decide)
  rw [show ({13,16381,2473453,16777183,33554167,44728351,49217527,200555743,255721471}:Finset ℕ) = insert 255721471 (({13,1951,16381,2473453,16777183,33554167,44728351,49217527,200555743}:Finset ℕ) \ ({1951}:Finset ℕ)) by decide]
  exact out

private theorem step31 {l : ℕ} (start : Derives (l+1) 255721471 0 200867255532373784442745261542645325315275374222849104412672 {13,16381,2473453,16777183,33554167,44728351,49217527,200555743,255721471}) :
    Derives l 257239111 0 1606938044258990275541962092341162602522202993782792835301376 {16381,16777183,33554167,44728351,49217527,200555743,255721471,257239111} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({13,16381,2473453,16777183,33554167,44728351,49217527,200555743,255721471}:Finset ℕ),f)) ≤ 200867255532373784442745261542645325315275374222849104412672) stop)
  have tail (small : z ≤ 257239111) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 257239111) : (2/(257239111-1):ℚ) + (2/(1073733343-1):ℚ) + (2/(1604445943-1):ℚ) + (2/(511442941-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,16381,2473453,16777183,33554167,44728351,49217527,200555743,255721471}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h13 := cn 13 (by decide)
    have h16381 := cn 16381 (by decide)
    have h2473453 := cn 2473453 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h33554167 := cn 33554167 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have h200555743 := cn 200555743 (by decide)
    have h255721471 := cn 255721471 (by decide)
    have a257239111 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=257239111) (U:={13,2473453})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p257239111 (Or.inr ⟨13,by decide⟩)
    have a1073733343 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1073733343) (U:={33554167})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1073733343 (Or.inr ⟨33554167,by decide⟩)
    have a1604445943 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1604445943) (U:={200555743})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1604445943 (Or.inr ⟨200555743,by decide⟩)
    have a511442941 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=511442941) (U:={255721471})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p511442941 (Or.inr ⟨255721471,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a257239111 a1073733343 a1604445943 a511442941 ⊢
    <;> linarith only [rn,h13,h16381,h2473453,h16777183,h33554167,h44728351,h49217527,h200555743,h255721471,a257239111,a1073733343,a1604445943,a511442941]
  have cut : 257239111 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=3) (j:=0) (p:=257239111) (U:={13,2473453}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p257239111 (by decide)
  rw [show ({16381,16777183,33554167,44728351,49217527,200555743,255721471,257239111}:Finset ℕ) = insert 257239111 (({13,16381,2473453,16777183,33554167,44728351,49217527,200555743,255721471}:Finset ℕ) \ ({13,2473453}:Finset ℕ)) by decide]
  exact out

private theorem step32 {l : ℕ} (start : Derives (l+1) 257239111 0 1606938044258990275541962092341162602522202993782792835301376 {16381,16777183,33554167,44728351,49217527,200555743,255721471,257239111}) :
    Derives l 511442941 0 3213876088517980551083924184682325205044405987565585670602752 {16381,16777183,33554167,44728351,49217527,200555743,257239111,511442941} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({16381,16777183,33554167,44728351,49217527,200555743,255721471,257239111}:Finset ℕ),f)) ≤ 1606938044258990275541962092341162602522202993782792835301376) stop)
  have tail (small : z ≤ 514478221) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 514478221) : (2/(1073733343-1):ℚ) + (2/(1604445943-1):ℚ) + (2/(514478221-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({16381,16777183,33554167,44728351,49217527,200555743,255721471,257239111}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h16381 := cn 16381 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h33554167 := cn 33554167 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have h200555743 := cn 200555743 (by decide)
    have h255721471 := cn 255721471 (by decide)
    have h257239111 := cn 257239111 (by decide)
    have a1073733343 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1073733343) (U:={33554167})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1073733343 (Or.inr ⟨33554167,by decide⟩)
    have a1604445943 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1604445943) (U:={200555743})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1604445943 (Or.inr ⟨200555743,by decide⟩)
    have a514478221 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=514478221) (U:={257239111})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p514478221 (Or.inr ⟨257239111,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1073733343 a1604445943 a514478221 ⊢
    <;> linarith only [rn,h16381,h16777183,h33554167,h44728351,h49217527,h200555743,h255721471,h257239111,a1073733343,a1604445943,a514478221]
  have cut : 514478221 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=511442941) (U:={255721471}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p511442941 (by decide)
  rw [show ({16381,16777183,33554167,44728351,49217527,200555743,257239111,511442941}:Finset ℕ) = insert 511442941 (({16381,16777183,33554167,44728351,49217527,200555743,255721471,257239111}:Finset ℕ) \ ({255721471}:Finset ℕ)) by decide]
  exact out

private theorem step33 {l : ℕ} (start : Derives (l+1) 511442941 0 3213876088517980551083924184682325205044405987565585670602752 {16381,16777183,33554167,44728351,49217527,200555743,257239111,511442941}) :
    Derives l 514478221 0 6427752177035961102167848369364650410088811975131171341205504 {16381,16777183,33554167,44728351,49217527,200555743,511442941,514478221} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({16381,16777183,33554167,44728351,49217527,200555743,257239111,511442941}:Finset ℕ),f)) ≤ 3213876088517980551083924184682325205044405987565585670602752) stop)
  have tail (small : z ≤ 514478221) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 514478221) : (2/(1073733343-1):ℚ) + (2/(1604445943-1):ℚ) + (2/(514478221-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({16381,16777183,33554167,44728351,49217527,200555743,257239111,511442941}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h16381 := cn 16381 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h33554167 := cn 33554167 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have h200555743 := cn 200555743 (by decide)
    have h257239111 := cn 257239111 (by decide)
    have h511442941 := cn 511442941 (by decide)
    have a1073733343 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1073733343) (U:={33554167})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1073733343 (Or.inr ⟨33554167,by decide⟩)
    have a1604445943 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1604445943) (U:={200555743})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1604445943 (Or.inr ⟨200555743,by decide⟩)
    have a514478221 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=514478221) (U:={257239111})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p514478221 (Or.inr ⟨257239111,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1073733343 a1604445943 a514478221 ⊢
    <;> linarith only [rn,h16381,h16777183,h33554167,h44728351,h49217527,h200555743,h257239111,h511442941,a1073733343,a1604445943,a514478221]
  have cut : 514478221 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=514478221) (U:={257239111}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p514478221 (by decide)
  rw [show ({16381,16777183,33554167,44728351,49217527,200555743,511442941,514478221}:Finset ℕ) = insert 514478221 (({16381,16777183,33554167,44728351,49217527,200555743,257239111,511442941}:Finset ℕ) \ ({257239111}:Finset ℕ)) by decide]
  exact out

private theorem step34 {l : ℕ} (start : Derives (l+1) 514478221 0 6427752177035961102167848369364650410088811975131171341205504 {16381,16777183,33554167,44728351,49217527,200555743,511442941,514478221}) :
    Derives l 1028956441 0 12855504354071922204335696738729300820177623950262342682411008 {16381,16777183,33554167,44728351,49217527,200555743,511442941,1028956441} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({16381,16777183,33554167,44728351,49217527,200555743,511442941,514478221}:Finset ℕ),f)) ≤ 6427752177035961102167848369364650410088811975131171341205504) stop)
  have tail (small : z ≤ 1073733343) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 1073733343) : (2/(1073733343-1):ℚ) + (2/(1604445943-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({16381,16777183,33554167,44728351,49217527,200555743,511442941,514478221}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h16381 := cn 16381 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h33554167 := cn 33554167 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have h200555743 := cn 200555743 (by decide)
    have h511442941 := cn 511442941 (by decide)
    have h514478221 := cn 514478221 (by decide)
    have a1073733343 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1073733343) (U:={33554167})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1073733343 (Or.inr ⟨33554167,by decide⟩)
    have a1604445943 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1604445943) (U:={200555743})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1604445943 (Or.inr ⟨200555743,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1073733343 a1604445943 ⊢
    <;> linarith only [rn,h16381,h16777183,h33554167,h44728351,h49217527,h200555743,h511442941,h514478221,a1073733343,a1604445943]
  have cut : 1073733343 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=1028956441) (U:={514478221}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p1028956441 (by decide)
  rw [show ({16381,16777183,33554167,44728351,49217527,200555743,511442941,1028956441}:Finset ℕ) = insert 1028956441 (({16381,16777183,33554167,44728351,49217527,200555743,511442941,514478221}:Finset ℕ) \ ({514478221}:Finset ℕ)) by decide]
  exact out

private theorem step35 {l : ℕ} (start : Derives (l+1) 1028956441 0 12855504354071922204335696738729300820177623950262342682411008 {16381,16777183,33554167,44728351,49217527,200555743,511442941,1028956441}) :
    Derives l 1073733343 0 411376139330301510538742295639337626245683966408394965837152256 {16381,16777183,44728351,49217527,200555743,511442941,1028956441,1073733343} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({16381,16777183,33554167,44728351,49217527,200555743,511442941,1028956441}:Finset ℕ),f)) ≤ 12855504354071922204335696738729300820177623950262342682411008) stop)
  have tail (small : z ≤ 1604445943) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 1604445943) : (2/(1604445943-1):ℚ) + (2/(2057912881-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({16381,16777183,33554167,44728351,49217527,200555743,511442941,1028956441}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h16381 := cn 16381 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h33554167 := cn 33554167 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have h200555743 := cn 200555743 (by decide)
    have h511442941 := cn 511442941 (by decide)
    have h1028956441 := cn 1028956441 (by decide)
    have a1604445943 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1604445943) (U:={200555743})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1604445943 (Or.inr ⟨200555743,by decide⟩)
    have a2057912881 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=2057912881) (U:={1028956441})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p2057912881 (Or.inr ⟨1028956441,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1604445943 a2057912881 ⊢
    <;> linarith only [rn,h16381,h16777183,h33554167,h44728351,h49217527,h200555743,h511442941,h1028956441,a1604445943,a2057912881]
  have cut : 1604445943 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=5) (j:=0) (p:=1073733343) (U:={33554167}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p1073733343 (by decide)
  rw [show ({16381,16777183,44728351,49217527,200555743,511442941,1028956441,1073733343}:Finset ℕ) = insert 1073733343 (({16381,16777183,33554167,44728351,49217527,200555743,511442941,1028956441}:Finset ℕ) \ ({33554167}:Finset ℕ)) by decide]
  exact out

private theorem step36 {l : ℕ} (start : Derives (l+1) 1073733343 0 411376139330301510538742295639337626245683966408394965837152256 {16381,16777183,44728351,49217527,200555743,511442941,1028956441,1073733343}) :
    Derives l 1604445943 0 3291009114642412084309938365114701009965471731267159726697218048 {16381,16777183,44728351,49217527,511442941,1028956441,1073733343,1604445943} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({16381,16777183,44728351,49217527,200555743,511442941,1028956441,1073733343}:Finset ℕ),f)) ≤ 411376139330301510538742295639337626245683966408394965837152256) stop)
  have tail (small : z ≤ 1604445943) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 1604445943) : (2/(1604445943-1):ℚ) + (2/(2057912881-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({16381,16777183,44728351,49217527,200555743,511442941,1028956441,1073733343}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h16381 := cn 16381 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have h200555743 := cn 200555743 (by decide)
    have h511442941 := cn 511442941 (by decide)
    have h1028956441 := cn 1028956441 (by decide)
    have h1073733343 := cn 1073733343 (by decide)
    have a1604445943 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=1604445943) (U:={200555743})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1604445943 (Or.inr ⟨200555743,by decide⟩)
    have a2057912881 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=2057912881) (U:={1028956441})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p2057912881 (Or.inr ⟨1028956441,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a1604445943 a2057912881 ⊢
    <;> linarith only [rn,h16381,h16777183,h44728351,h49217527,h200555743,h511442941,h1028956441,h1073733343,a1604445943,a2057912881]
  have cut : 1604445943 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=3) (j:=0) (p:=1604445943) (U:={200555743}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p1604445943 (by decide)
  rw [show ({16381,16777183,44728351,49217527,511442941,1028956441,1073733343,1604445943}:Finset ℕ) = insert 1604445943 (({16381,16777183,44728351,49217527,200555743,511442941,1028956441,1073733343}:Finset ℕ) \ ({200555743}:Finset ℕ)) by decide]
  exact out

private theorem step37 {l : ℕ} (start : Derives (l+1) 1604445943 0 3291009114642412084309938365114701009965471731267159726697218048 {16381,16777183,44728351,49217527,511442941,1028956441,1073733343,1604445943}) :
    Derives l 2057912881 0 6582018229284824168619876730229402019930943462534319453394436096 {16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({16381,16777183,44728351,49217527,511442941,1028956441,1073733343,1604445943}:Finset ℕ),f)) ≤ 3291009114642412084309938365114701009965471731267159726697218048) stop)
  have tail (small : z ≤ 2057912881) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 2057912881) : (2/(2057912881-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({16381,16777183,44728351,49217527,511442941,1028956441,1073733343,1604445943}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h16381 := cn 16381 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have h511442941 := cn 511442941 (by decide)
    have h1028956441 := cn 1028956441 (by decide)
    have h1073733343 := cn 1073733343 (by decide)
    have h1604445943 := cn 1604445943 (by decide)
    have a2057912881 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=2057912881) (U:={1028956441})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p2057912881 (Or.inr ⟨1028956441,by decide⟩)
    norm_num [Finset.sum_insert,Finset.prod_insert] at a2057912881 ⊢
    <;> linarith only [rn,h16381,h16777183,h44728351,h49217527,h511442941,h1028956441,h1073733343,h1604445943,a2057912881]
  have cut : 2057912881 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=1) (j:=0) (p:=2057912881) (U:={1028956441}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p2057912881 (by decide)
  rw [show ({16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881}:Finset ℕ) = insert 2057912881 (({16381,16777183,44728351,49217527,511442941,1028956441,1073733343,1604445943}:Finset ℕ) \ ({1028956441}:Finset ℕ)) by decide]
  exact out

private theorem step38 {l : ℕ} (start : Derives (l+1) 2057912881 0 6582018229284824168619876730229402019930943462534319453394436096 {16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881}) :
    Derives l 2147483647 0 14134776518227074636666380005943348126619871175004951664972849610340958208 {16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881,2147483647} := by
  rcases start with stop | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881}:Finset ℕ),f)) ≤ 6582018229284824168619876730229402019930943462534319453394436096) stop)
  have tail (small : z ≤ 2147483647) : (8/(3*((2:ℚ)^31-2))) ≤ 8/(3*((2:ℚ)^e-2)) := by
    exact mersennePrice (m:=31) row (le_trans small (by decide +kernel)) p2147483647 (by decide +kernel)
  have charge (small : z ≤ 2147483647) : (0:ℚ) ≤ (0:ℚ)*rate + ∑ f∈({16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881}:Finset ℕ),cost f := by
    obtain ⟨rn,cn⟩ := pricesNonnegative row
    have h16381 := cn 16381 (by decide)
    have h16777183 := cn 16777183 (by decide)
    have h44728351 := cn 44728351 (by decide)
    have h49217527 := cn 49217527 (by decide)
    have h511442941 := cn 511442941 (by decide)
    have h1073733343 := cn 1073733343 (by decide)
    have h1604445943 := cn 1604445943 (by decide)
    have h2057912881 := cn 2057912881 (by decide)
    norm_num [Finset.sum_insert,Finset.prod_insert] 
    <;> linarith only [rn,h16381,h16777183,h44728351,h49217527,h511442941,h1073733343,h1604445943,h2057912881]
  have cut : 2147483647 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have out := edgeAt (k:=31) (j:=0) (p:=2147483647) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) p2147483647 (by decide)
  rw [show ({16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881,2147483647}:Finset ℕ) = insert 2147483647 (({16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
  exact out

private theorem lower39 {l : ℕ} (w : Derives l 2147483647 0 14134776518227074636666380005943348126619871175004951664972849610340958208 {16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881,2147483647}) : 1 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => omega

private theorem lower38 {l : ℕ} (w : Derives l 2057912881 0 6582018229284824168619876730229402019930943462534319453394436096 {16381,16777183,44728351,49217527,511442941,1073733343,1604445943,2057912881}) : 2 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower39 (step38 w))

private theorem lower37 {l : ℕ} (w : Derives l 1604445943 0 3291009114642412084309938365114701009965471731267159726697218048 {16381,16777183,44728351,49217527,511442941,1028956441,1073733343,1604445943}) : 3 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower38 (step37 w))

private theorem lower36 {l : ℕ} (w : Derives l 1073733343 0 411376139330301510538742295639337626245683966408394965837152256 {16381,16777183,44728351,49217527,200555743,511442941,1028956441,1073733343}) : 4 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower37 (step36 w))

private theorem lower35 {l : ℕ} (w : Derives l 1028956441 0 12855504354071922204335696738729300820177623950262342682411008 {16381,16777183,33554167,44728351,49217527,200555743,511442941,1028956441}) : 5 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower36 (step35 w))

private theorem lower34 {l : ℕ} (w : Derives l 514478221 0 6427752177035961102167848369364650410088811975131171341205504 {16381,16777183,33554167,44728351,49217527,200555743,511442941,514478221}) : 6 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower35 (step34 w))

private theorem lower33 {l : ℕ} (w : Derives l 511442941 0 3213876088517980551083924184682325205044405987565585670602752 {16381,16777183,33554167,44728351,49217527,200555743,257239111,511442941}) : 7 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower34 (step33 w))

private theorem lower32 {l : ℕ} (w : Derives l 257239111 0 1606938044258990275541962092341162602522202993782792835301376 {16381,16777183,33554167,44728351,49217527,200555743,255721471,257239111}) : 8 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower33 (step32 w))

private theorem lower31 {l : ℕ} (w : Derives l 255721471 0 200867255532373784442745261542645325315275374222849104412672 {13,16381,2473453,16777183,33554167,44728351,49217527,200555743,255721471}) : 9 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower32 (step31 w))

private theorem lower30 {l : ℕ} (w : Derives l 200555743 0 1532495540865888858358347027150309183618739122183602176 {13,1951,16381,2473453,16777183,33554167,44728351,49217527,200555743}) : 10 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower31 (step30 w))

private theorem lower29 {l : ℕ} (w : Derives l 49217527 0 47890485652059026823698344598447161988085597568237568 {13,1951,16381,2473453,6267367,16777183,33554167,44728351,49217527}) : 11 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower30 (step29 w))

private theorem lower28 {l : ℕ} (w : Derives l 44728351 0 5986310706507378352962293074805895248510699696029696 {13,1951,16381,2473453,6152191,6267367,16777183,33554167,44728351}) : 12 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower29 (step28 w))

private theorem lower27 {l : ℕ} (w : Derives l 33554167 0 187072209578355573530071658587684226515959365500928 {13,1951,16381,1397761,2473453,6152191,6267367,16777183,33554167}) : 13 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower28 (step27 w))

private theorem lower26 {l : ℕ} (w : Derives l 16777183 0 23384026197294446691258957323460528314494920687616 {13,1951,16381,1397761,2473453,4194271,6152191,6267367,16777183}) : 14 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower27 (step26 w))

private theorem lower25 {l : ℕ} (w : Derives l 6267367 0 730750818665451459101842416358141509827966271488 {13,1951,16381,524287,1397761,2473453,4194271,6152191,6267367}) : 15 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower26 (step25 w))

private theorem lower24 {l : ℕ} (w : Derives l 6152191 0 91343852333181432387730302044767688728495783936 {13,1951,16381,524287,783421,1397761,2473453,4194271,6152191}) : 16 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower25 (step24 w))

private theorem lower23 {l : ℕ} (w : Derives l 4194271 0 11150372599265311570767859136324180752990208 {13,751,1951,16381,524287,783421,1397761,2473453,4194271}) : 17 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower24 (step23 w))

private theorem lower22 {l : ℕ} (w : Derives l 2473453 0 348449143727040986586495598010130648530944 {13,751,1951,16381,131071,524287,783421,1397761,2473453}) : 18 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower23 (step22 w))

private theorem lower21 {l : ℕ} (w : Derives l 1397761 0 174224571863520493293247799005065324265472 {13,751,1951,16381,131071,524287,783421,1236727,1397761}) : 19 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower22 (step21 w))

private theorem lower20 {l : ℕ} (w : Derives l 1236727 0 87112285931760246646623899502532662132736 {13,127,751,1951,5503,16381,131071,524287,783421,1236727}) : 20 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower21 (step20 w))

private theorem lower19 {l : ℕ} (w : Derives l 783421 0 10889035741470030830827987437816582766592 {13,127,751,1951,5503,16381,131071,154591,524287,783421}) : 21 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower20 (step19 w))

private theorem lower18 {l : ℕ} (w : Derives l 524287 0 5444517870735015415413993718908291383296 {13,127,751,1951,5503,16381,131071,154591,391711,524287}) : 22 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower19 (step18 w))

private theorem lower17 {l : ℕ} (w : Derives l 391711 0 10384593717069655257060992658440192 {13,127,751,1951,5503,16381,131071,154591,391711}) : 23 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower18 (step17 w))

private theorem lower16 {l : ℕ} (w : Derives l 154591 0 324518553658426726783156020576256 {13,127,751,1951,5503,12241,16381,131071,154591}) : 24 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower17 (step16 w))

private theorem lower15 {l : ℕ} (w : Derives l 131071 0 10141204801825835211973625643008 {13,127,751,1951,4831,5503,12241,16381,131071}) : 25 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower16 (step15 w))

private theorem lower14 {l : ℕ} (w : Derives l 16381 0 77371252455336267181195264 {13,127,751,1951,4831,5503,12241,16381}) : 26 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower15 (step14 w))

private theorem lower13 {l : ℕ} (w : Derives l 12241 0 38685626227668133590597632 {13,127,751,1951,4831,5503,8191,12241}) : 27 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower14 (step13 w))

private theorem lower12 {l : ℕ} (w : Derives l 8191 0 19342813113834066795298816 {13,127,751,1951,4831,5503,6121,8191}) : 28 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower13 (step12 w))

private theorem lower11 {l : ℕ} (w : Derives l 6121 0 2361183241434822606848 {13,127,751,1951,4831,5503,6121}) : 29 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower12 (step11 w))

private theorem lower10 {l : ℕ} (w : Derives l 5503 0 1180591620717411303424 {13,127,751,1951,3061,4831,5503}) : 30 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower11 (step10 w))

private theorem lower9 {l : ℕ} (w : Derives l 4831 0 9223372036854775808 {13,43,127,751,1951,3061,4831}) : 31 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower10 (step9 w))

private theorem lower8 {l : ℕ} (w : Derives l 3061 0 288230376151711744 {13,43,127,151,751,1951,3061}) : 32 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower9 (step8 w))

private theorem lower7 {l : ℕ} (w : Derives l 1951 0 144115188075855872 {13,43,127,151,751,1531,1951}) : 33 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower8 (step7 w))

private theorem lower6 {l : ℕ} (w : Derives l 1531 0 4503599627370496 {13,43,61,127,151,751,1531}) : 34 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower7 (step6 w))

private theorem lower5 {l : ℕ} (w : Derives l 751 0 1125899906842624 {13,43,61,127,151,383,751}) : 35 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower6 (step5 w))

private theorem lower4 {l : ℕ} (w : Derives l 383 0 70368744177664 {13,43,47,61,127,151,383}) : 36 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower5 (step4 w))

private theorem lower3 {l : ℕ} (w : Derives l 151 1 549755813888 {13,43,47,61,127,151}) : 37 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower4 (step3 w))

private theorem lower2 {l : ℕ} (w : Derives l 127 1 68719476736 {13,19,43,47,61,127}) : 38 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower3 (step2 w))

private theorem lower1 {l : ℕ} (w : Derives l 61 1 536870912 {13,19,43,47,61}) : 39 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower2 (step1 w))

private theorem lower0 {l : ℕ} (w : Derives l 47 1 268435456 {13,19,31,43,47}) : 40 ≤ l := by
  cases l with
  | zero => exact False.elim w
  | succ t => exact Nat.succ_le_succ (lower1 (step0 w))

theorem minimumFuel {l : ℕ} (w : HasWitness l 47 1 268435456 {13,19,31,43,47}) : 40 ≤ l :=
  lower0 (hasWitness_derives w)

end MathFleet.W406.UnavoidableDepth
