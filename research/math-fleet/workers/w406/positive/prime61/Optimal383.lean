import MathFleet.W406.ForcedPath
import MathFleet.W406.HorizonFreePrice

/-! At W114 zero boundary 4927, the original cutoff 1532 attains the minimum
allowed by the price inequalities. Its four children are exactly necessary
and sufficient. The numeric prices below come from W114's original policy
at preorder 217267 and the new lower bound holds for every possible policy. -/
open Finset

namespace MathFleet.W406.Optimal383
open MathFleet.W114

set_option maxRecDepth 32768

private abbrev X : Finset ℕ := {13,43,47,61,127,151,383}
private abbrev D : ℕ := 70368744177664
private abbrev s487 : State := ⟨487,0,562949953421312,{13,43,47,127,151,383,487}⟩
private abbrev s751 : State := ⟨751,0,1125899906842624,{13,43,61,127,151,383,751}⟩
private abbrev s1117 : State := ⟨1117,0,140737488355328,{47,61,127,151,383,1117}⟩
private abbrev s1531 : State := ⟨1531,0,281474976710656,{13,43,47,61,127,151,1531}⟩
private abbrev successors : Finset State := {s487,s751,s1117,s1531}
private abbrev stateAt (l : ℕ) (s : State) := Derives l s.lower s.threes s.scale s.factors

theorem cutoff_minimal {z H e : ℕ} {cost : ℕ→ℚ} {rate : ℚ}
    (row : Bounds 383 0 D X z H e cost rate) : 1531 < z := by
  by_contra! cutoff
  have bound := lt_trans (MathFleet.W406.ForcedPath.budgetParts row).1
    (show 1-((D:ℚ)/(3^(0+1)*(∏f∈X,f):ℕ))/2 < 1/270 by decide +kernel)
  have pricing := row
  obtain ⟨_,hH,_,_,hc,_,_,_,_⟩ := pricing
  have pos : (1:ℚ) < H := by exact_mod_cast (show 1<H by omega)
  have nonneg : 0 ≤ 2/((H:ℚ)-1) := div_nonneg (by norm_num) (by linarith)
  have contained : ({13,43,61,383}:Finset ℕ) ⊆ X := by decide
  have subtotal := Finset.sum_le_sum_of_subset_of_nonneg (f:=cost) contained
    (fun f hf _ => nonneg.trans (hc f hf))
  have selected : cost 13 + (cost 43 + (cost 61 + cost 383)) ≤ ∑ f∈X,cost f := by
    norm_num [Finset.sum_insert] at subtotal ⊢
    exact subtotal
  have p1531 := MathFleet.W406.ForcedPrice.horizonFree (k:=2) (j:=0) (q:=1531) (U:={383})
    row (by decide) (by decide) (by decide) (by decide) cutoff (by decide) (Or.inr ⟨383,by decide⟩)
  have p1663 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=1663) (U:={13})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (Or.inr ⟨13,by decide⟩)
  have p1951 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (Or.inr ⟨61,by decide⟩)
  have p5503 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
    row (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (Or.inr ⟨43,by decide⟩)
  norm_num only [Nat.cast_zero,zero_mul,zero_add,Finset.sum_singleton,Nat.cast_ofNat] at bound p1531 p1663 p1951 p5503
  linarith only [bound,selected,p1531,p1663,p1951,p5503]

private def originalCost (f : ℕ) : ℚ :=
  (if f=13 then 5168433 else if f=43 then 1561239 else if f=61 then 4405095
   else if f=151 then 1778455 else if f=383 then 87612 else 30664)/4294967296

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

private def hasDivisor (n : ℕ) : Bool :=
  [3,5,7,11,17,31,43,53,127].any fun d => decide (1 < d ∧ d < n ∧ n % d = 0)

private theorem composite_of_divisor {n : ℕ} (h : hasDivisor n = true) : ¬n.Prime := by
  unfold hasDivisor at h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨big,small,divides⟩ : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true hd
  intro prime
  rcases (Nat.dvd_prime prime).1 (Nat.dvd_of_mod_eq_zero divides) with h | h <;> omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem original_row : Bounds 383 0 D X 1532 280140 13 originalCost (30664/4294967296) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  have priced : ∀ k : Fin ((280140+1).log2+1), ∀ j : Fin (0+1), ∀ U∈X.powerset,
      let q := candidate k j U
      1 ≤ k.val → 1532 ≤ q → q ≤ 280140 → j.val ≠ 0 ∨ U.Nonempty →
      2/((q:ℚ)-1) ≤ (j.val:ℚ)*(30664/4294967296) + ∑f∈U,originalCost f ∨ hasDivisor q = true := by
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  intro k j U hU
  dsimp only
  intro hk hlo hhi hprime used
  rcases priced k j U hU hk hlo hhi used with ok | bad
  · exact ok
  · exact False.elim (composite_of_divisor bad hprime)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem original_edges : Edges (fun b c d fs => (⟨b,c,d,fs⟩ : State)∈successors) 383 0 D X 1532 := by
  intro k j U hU
  dsimp only
  intro hk hlo hhi hprime allowed
  have alternatives : (candidate k.val j.val U = 487 ∧ 0-j.val=0 ∧ D*2^k.val=562949953421312 ∧
        insert (candidate k.val j.val U) (X \ U)={13,43,47,127,151,383,487}) ∨
      (candidate k.val j.val U = 751 ∧ 0-j.val=0 ∧ D*2^k.val=1125899906842624 ∧
        insert (candidate k.val j.val U) (X \ U)={13,43,61,127,151,383,751}) ∨
      (candidate k.val j.val U = 1117 ∧ 0-j.val=0 ∧ D*2^k.val=140737488355328 ∧
        insert (candidate k.val j.val U) (X \ U)={47,61,127,151,383,1117}) ∨
      (candidate k.val j.val U = 1531 ∧ 0-j.val=0 ∧ D*2^k.val=281474976710656 ∧
        insert (candidate k.val j.val U) (X \ U)={13,43,47,61,127,151,1531}) := by
    revert k j U hU hk hlo hhi hprime allowed
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  rcases alternatives with ⟨hq,hc,hd,hx⟩ | ⟨hq,hc,hd,hx⟩ | ⟨hq,hc,hd,hx⟩ | ⟨hq,hc,hd,hx⟩
  · rw [hx,hq,hc,hd]
    change s487 ∈ successors
    simp [successors]
  · rw [hx,hq,hc,hd]
    change s751 ∈ successors
    simp [successors]
  · rw [hx,hq,hc,hd]
    change s1117 ∈ successors
    simp [successors]
  · rw [hx,hq,hc,hd]
    change s1531 ∈ successors
    simp [successors]

theorem all_four_iff {l : ℕ} :
    Derives (l+1) 383 0 D X ↔
      stateAt l s487 ∧ stateAt l s751 ∧ stateAt l s1117 ∧ stateAt l s1531 := by
  constructor
  · intro root
    rcases root with ht | ⟨z,H,e,cost,rate,row,edges⟩
    · exact False.elim ((by decide : ¬2*(3^(0+1)*(∏ f∈X,f))≤D) ht)
    have cutoff := cutoff_minimal row
    have idx (k : ℕ) (bound : 2^k≤z+1) : k<(z+1).log2+1 :=
      Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero z)).2 bound)
    have e487 := edges ⟨3,idx 3 (by omega)⟩ ⟨0, by decide⟩ {61} (by decide) (by exact (show 1 ≤ (3 : ℕ) by decide +kernel))
      (by exact (show (383 : ℕ) < 487 by decide +kernel)) (show 487<z by omega) (by exact (show Nat.Prime 487 by decide +kernel)) (by exact (show 487 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
    have e751 := edges ⟨4,idx 4 (by omega)⟩ ⟨0, by decide⟩ {47} (by decide) (by exact (show 1 ≤ (4 : ℕ) by decide +kernel))
      (by exact (show (383 : ℕ) < 751 by decide +kernel)) (show 751<z by omega) (by exact (show Nat.Prime 751 by decide +kernel)) (by exact (show 751 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
    have e1117 := edges ⟨1,idx 1 (by omega)⟩ ⟨0, by decide⟩ {13,43} (by decide) (by exact (show 1 ≤ (1 : ℕ) by decide +kernel))
      (by exact (show (383 : ℕ) < 1117 by decide +kernel)) (show 1117<z by omega) (by exact (show Nat.Prime 1117 by decide +kernel)) (by exact (show 1117 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
    have e1531 := edges ⟨2,idx 2 (by omega)⟩ ⟨0, by decide⟩ {383} (by decide) (by exact (show 1 ≤ (2 : ℕ) by decide +kernel))
      (by exact (show (383 : ℕ) < 1531 by decide +kernel)) cutoff (by exact (show Nat.Prime 1531 by decide +kernel)) (by exact (show 1531 ∉ ({23,137,547} : Finset ℕ) by decide +kernel))
    refine ⟨?_,?_,?_,?_⟩
    · change Derives l 487 0 562949953421312 s487.factors
      rw [show s487.factors = insert 487 (X \ {61}) by decide]
      exact e487
    · change Derives l 751 0 1125899906842624 s751.factors
      rw [show s751.factors = insert 751 (X \ {47}) by decide]
      exact e751
    · change Derives l 1117 0 140737488355328 s1117.factors
      rw [show s1117.factors = insert 1117 (X \ {13,43}) by decide]
      exact e1117
    · change Derives l 1531 0 281474976710656 s1531.factors
      rw [show s1531.factors = insert 1531 (X \ {383}) by decide]
      exact e1531
  · rintro ⟨a,b,c,d⟩
    apply derive_row original_row successors original_edges
    intro st mem
    simp only [successors,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
    · exact d

end MathFleet.W406.Optimal383
