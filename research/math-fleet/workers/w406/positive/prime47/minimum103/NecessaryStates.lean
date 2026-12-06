import MathFleet.W406.NecessaryCutoff
import MathFleet.W114.WitnessDerives

/-! Necessary states and exact recursion depth for the prime-103 child of the prime-47
reduction. TheBarLab supplied the witness relation. W43, W36, and W114 provided the
original traces. The five horizon-free price contradictions hold for every witness. -/

open Finset
namespace MathFleet.W406.MinimumTail103
open MathFleet.W114 MathFleet.W406.ForcedForest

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

private theorem nonnegative {b c D z H e f : ℕ} {X : Finset ℕ} {cost : ℕ → ℚ}
    {rate : ℚ} (row : Bounds b c D X z H e cost rate) (mem : f ∈ X) :
    0 ≤ cost f := by
  obtain ⟨_,hH,_,_,hc,_,_,_,_⟩ := row
  have pos : (1:ℚ) < H := by exact_mod_cast (show 1 < H by omega)
  exact (div_nonneg (by norm_num) (sub_nonneg.mpr pos.le)).trans (hc f mem)

theorem row369501 {F : Family} (hr : Row F 103 1 2147483648 {19,31,43,47,103}) :
    F 127 1 274877906944 {19,31,43,47,103,127} ∧
    F 151 1 17179869184 {31,43,47,103,151} ∧
    F 113 0 4294967296 {31,43,47,103,113} := by
  rcases hr with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(1+1)*(∏ f∈({19,31,43,47,103}:Finset ℕ), f)) ≤ 2147483648) terminal)
  have tail (h : z ≤ 151) : 8/(3*((2:ℚ)^13-2)) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans h (by decide)) (by norm_num) (by decide)
  have charge (h : z ≤ 151) :
      2/(191-1) + 2/(151-1) + 2/(991-1) + 2/(5503-1) + 2/(751-1) + 2/(823-1) ≤ (1:ℚ)*rate+∑ f∈({19,31,43,47,103}:Finset ℕ),cost f := by
    have a191 := MathFleet.W406.ForcedPrice.horizonFree (k:=6) (j:=1) (q:=191) (U:=∅)
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inl (by decide))
    have a151 := MathFleet.W406.ForcedPrice.horizonFree (k:=3) (j:=0) (q:=151) (U:={19})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨19,by decide⟩)
    have a991 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨31,by decide⟩)
    have a5503 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨43,by decide⟩)
    have a751 := MathFleet.W406.ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨47,by decide⟩)
    have a823 := MathFleet.W406.ForcedPrice.horizonFree (k:=3) (j:=0) (q:=823) (U:={103})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨103,by decide⟩)
    norm_num [Finset.sum_insert] at a191 a151 a991 a5503 a751 a823 ⊢
      <;> linarith only [a191, a151, a991, a5503, a751, a823]
  have cut : 151 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have e127 := edgeAt (k:=7) (j:=0) (p:=127) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s127 : F 127 1 274877906944 {19,31,43,47,103,127} := by
    rw [show ({19,31,43,47,103,127}:Finset ℕ) = insert 127 (({19,31,43,47,103}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
    exact e127
  have e151 := edgeAt (k:=3) (j:=0) (p:=151) (U:={19}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s151 : F 151 1 17179869184 {31,43,47,103,151} := by
    rw [show ({31,43,47,103,151}:Finset ℕ) = insert 151 (({19,31,43,47,103}:Finset ℕ) \ ({19}:Finset ℕ)) by decide]
    exact e151
  have e113 := edgeAt (k:=1) (j:=1) (p:=113) (U:={19}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s113 : F 113 0 4294967296 {31,43,47,103,113} := by
    rw [show ({31,43,47,103,113}:Finset ℕ) = insert 113 (({19,31,43,47,103}:Finset ℕ) \ ({19}:Finset ℕ)) by decide]
    exact e113
  exact ⟨s127, s151, s113⟩

theorem row369502 {F : Family} (hr : Row F 113 0 4294967296 {31,43,47,103,113}) :
    F 127 0 549755813888 {31,43,47,103,113,127} := by
  rcases hr with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({31,43,47,103,113}:Finset ℕ), f)) ≤ 4294967296) terminal)
  have tail (h : z ≤ 127) : 8/(3*((2:ℚ)^7-2)) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=7) row (le_trans h (by decide)) (by norm_num) (by decide)
  have charge (h : z ≤ 127) :
      2/(991-1) + 2/(5503-1) + 2/(751-1) + 2/(823-1) + 2/(28927-1) ≤ (0:ℚ)*rate+∑ f∈({31,43,47,103,113}:Finset ℕ),cost f := by
    have a991 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨31,by decide⟩)
    have a5503 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨43,by decide⟩)
    have a751 := MathFleet.W406.ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨47,by decide⟩)
    have a823 := MathFleet.W406.ForcedPrice.horizonFree (k:=3) (j:=0) (q:=823) (U:={103})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨103,by decide⟩)
    have a28927 := MathFleet.W406.ForcedPrice.horizonFree (k:=8) (j:=0) (q:=28927) (U:={113})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨113,by decide⟩)
    norm_num [Finset.sum_insert] at a991 a5503 a751 a823 a28927 ⊢
      <;> linarith only [a991, a5503, a751, a823, a28927]
  have cut : 127 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have e127 := edgeAt (k:=7) (j:=0) (p:=127) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s127 : F 127 0 549755813888 {31,43,47,103,113,127} := by
    rw [show ({31,43,47,103,113,127}:Finset ℕ) = insert 127 (({31,43,47,103,113}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
    exact e127
  exact s127

theorem row369504 {F : Family} (hr : Row F 127 1 274877906944 {19,31,43,47,103,127}) :
    F 191 0 17592186044416 {19,31,43,47,103,127,191} ∧
    F 151 1 2199023255552 {31,43,47,103,127,151} := by
  rcases hr with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(1+1)*(∏ f∈({19,31,43,47,103,127}:Finset ℕ), f)) ≤ 274877906944) terminal)
  have tail (h : z ≤ 191) : 8/(3*((2:ℚ)^13-2)) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans h (by decide)) (by norm_num) (by decide)
  have charge (h : z ≤ 191) :
      2/(191-1) + 2/(607-1) + 2/(991-1) + 2/(5503-1) + 2/(751-1) + 2/(823-1) ≤ (1:ℚ)*rate+∑ f∈({19,31,43,47,103,127}:Finset ℕ),cost f := by
    have a191 := MathFleet.W406.ForcedPrice.horizonFree (k:=6) (j:=1) (q:=191) (U:=∅)
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inl (by decide))
    have a607 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=607) (U:={19})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨19,by decide⟩)
    have a991 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨31,by decide⟩)
    have a5503 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨43,by decide⟩)
    have a751 := MathFleet.W406.ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨47,by decide⟩)
    have a823 := MathFleet.W406.ForcedPrice.horizonFree (k:=3) (j:=0) (q:=823) (U:={103})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨103,by decide⟩)
    have s127 := nonnegative (f:=127) row (by decide)
    norm_num [Finset.sum_insert] at a191 a607 a991 a5503 a751 a823 ⊢
      <;> linarith only [a191, a607, a991, a5503, a751, a823, s127]
  have cut : 191 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have e191 := edgeAt (k:=6) (j:=1) (p:=191) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s191 : F 191 0 17592186044416 {19,31,43,47,103,127,191} := by
    rw [show ({19,31,43,47,103,127,191}:Finset ℕ) = insert 191 (({19,31,43,47,103,127}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
    exact e191
  have e151 := edgeAt (k:=3) (j:=0) (p:=151) (U:={19}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s151 : F 151 1 2199023255552 {31,43,47,103,127,151} := by
    rw [show ({31,43,47,103,127,151}:Finset ℕ) = insert 151 (({19,31,43,47,103,127}:Finset ℕ) \ ({19}:Finset ℕ)) by decide]
    exact e151
  exact ⟨s191, s151⟩

theorem row369505 {F : Family} (hr : Row F 151 1 2199023255552 {31,43,47,103,127,151}) :
    F 191 0 140737488355328 {31,43,47,103,127,151,191} ∧
    F 383 0 281474976710656 {31,43,47,103,127,151,383} ∧
    F 257 0 4398046511104 {31,47,103,127,151,257} ∧
    F 281 0 4398046511104 {31,43,103,127,151,281} := by
  rcases hr with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(1+1)*(∏ f∈({31,43,47,103,127,151}:Finset ℕ), f)) ≤ 2199023255552) terminal)
  have tail (h : z ≤ 383) : 8/(3*((2:ℚ)^13-2)) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans h (by decide)) (by norm_num) (by decide)
  have charge (h : z ≤ 383) :
      2/(383-1) + 2/(991-1) + 2/(5503-1) + 2/(751-1) + 2/(823-1) + 2/(4831-1) ≤ (1:ℚ)*rate+∑ f∈({31,43,47,103,127,151}:Finset ℕ),cost f := by
    have a383 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=1) (q:=383) (U:=∅)
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inl (by decide))
    have a991 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨31,by decide⟩)
    have a5503 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨43,by decide⟩)
    have a751 := MathFleet.W406.ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨47,by decide⟩)
    have a823 := MathFleet.W406.ForcedPrice.horizonFree (k:=3) (j:=0) (q:=823) (U:={103})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨103,by decide⟩)
    have a4831 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨151,by decide⟩)
    have s127 := nonnegative (f:=127) row (by decide)
    norm_num [Finset.sum_insert] at a383 a991 a5503 a751 a823 a4831 ⊢
      <;> linarith only [a383, a991, a5503, a751, a823, a4831, s127]
  have cut : 383 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have e191 := edgeAt (k:=6) (j:=1) (p:=191) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s191 : F 191 0 140737488355328 {31,43,47,103,127,151,191} := by
    rw [show ({31,43,47,103,127,151,191}:Finset ℕ) = insert 191 (({31,43,47,103,127,151}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
    exact e191
  have e383 := edgeAt (k:=7) (j:=1) (p:=383) (U:=∅) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s383 : F 383 0 281474976710656 {31,43,47,103,127,151,383} := by
    rw [show ({31,43,47,103,127,151,383}:Finset ℕ) = insert 383 (({31,43,47,103,127,151}:Finset ℕ) \ (∅:Finset ℕ)) by decide]
    exact e383
  have e257 := edgeAt (k:=1) (j:=1) (p:=257) (U:={43}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s257 : F 257 0 4398046511104 {31,47,103,127,151,257} := by
    rw [show ({31,47,103,127,151,257}:Finset ℕ) = insert 257 (({31,43,47,103,127,151}:Finset ℕ) \ ({43}:Finset ℕ)) by decide]
    exact e257
  have e281 := edgeAt (k:=1) (j:=1) (p:=281) (U:={47}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s281 : F 281 0 4398046511104 {31,43,103,127,151,281} := by
    rw [show ({31,43,103,127,151,281}:Finset ℕ) = insert 281 (({31,43,47,103,127,151}:Finset ℕ) \ ({47}:Finset ℕ)) by decide]
    exact e281
  exact ⟨s191, s383, s257, s281⟩

theorem row369506 {F : Family} (hr : Row F 191 0 140737488355328 {31,43,47,103,127,151,191}) :
    F 751 0 2251799813685248 {31,43,103,127,151,191,751} := by
  rcases hr with terminal | ⟨z,H,e,cost,rate,row,edges⟩
  · exact False.elim ((by decide +kernel : ¬ 2*(3^(0+1)*(∏ f∈({31,43,47,103,127,151,191}:Finset ℕ), f)) ≤ 140737488355328) terminal)
  have tail (h : z ≤ 751) : 8/(3*((2:ℚ)^13-2)) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans h (by decide)) (by norm_num) (by decide)
  have charge (h : z ≤ 751) :
      2/(991-1) + 2/(5503-1) + 2/(751-1) + 2/(823-1) + 2/(4831-1) ≤ (0:ℚ)*rate+∑ f∈({31,43,47,103,127,151,191}:Finset ℕ),cost f := by
    have a991 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=991) (U:={31})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨31,by decide⟩)
    have a5503 := MathFleet.W406.ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨43,by decide⟩)
    have a751 := MathFleet.W406.ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨47,by decide⟩)
    have a823 := MathFleet.W406.ForcedPrice.horizonFree (k:=3) (j:=0) (q:=823) (U:={103})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨103,by decide⟩)
    have a4831 := MathFleet.W406.ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans h (by decide))
      (by norm_num) (Or.inr ⟨151,by decide⟩)
    have s127 := nonnegative (f:=127) row (by decide)
    have s191 := nonnegative (f:=191) row (by decide)
    norm_num [Finset.sum_insert] at a991 a5503 a751 a823 a4831 ⊢
      <;> linarith only [a991, a5503, a751, a823, a4831, s127, s191]
  have cut : 751 < z := cutoffFromBudget row tail charge (by decide +kernel)
  have e751 := edgeAt (k:=4) (j:=0) (p:=751) (U:={47}) edges
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by omega) (by norm_num) (by decide)
  have s751 : F 751 0 2251799813685248 {31,43,103,127,151,191,751} := by
    rw [show ({31,43,103,127,151,191,751}:Finset ℕ) = insert 751 (({31,43,47,103,127,151,191}:Finset ℕ) \ ({47}:Finset ℕ)) by decide]
    exact e751
  exact s751

private theorem fuel369507 {l : ℕ} (h : Derives l 751 0 2251799813685248 {31,43,103,127,151,191,751}) : 1 ≤ l := by
  cases l with
  | zero => exact False.elim h
  | succ l =>
    omega

private theorem fuel369506 {l : ℕ} (h : Derives l 191 0 140737488355328 {31,43,47,103,127,151,191}) : 2 ≤ l := by
  cases l with
  | zero => exact False.elim h
  | succ l =>
    have v369507 := row369506 h
    have minimum := fuel369507 v369507
    omega

private theorem fuel369505 {l : ℕ} (h : Derives l 151 1 2199023255552 {31,43,47,103,127,151}) : 3 ≤ l := by
  cases l with
  | zero => exact False.elim h
  | succ l =>
    obtain ⟨v369506,v369510,v369508,v369509⟩ := row369505 h
    have minimum := fuel369506 v369506
    omega

private theorem fuel369504 {l : ℕ} (h : Derives l 127 1 274877906944 {19,31,43,47,103,127}) : 4 ≤ l := by
  cases l with
  | zero => exact False.elim h
  | succ l =>
    obtain ⟨v369511,v369505⟩ := row369504 h
    have minimum := fuel369505 v369505
    omega

private theorem fuel369501 {l : ℕ} (h : Derives l 103 1 2147483648 {19,31,43,47,103}) : 5 ≤ l := by
  cases l with
  | zero => exact False.elim h
  | succ l =>
    obtain ⟨v369504,v369512,v369502⟩ := row369501 h
    have minimum := fuel369504 v369504
    omega

theorem five_required {l : ℕ} (h : HasWitness l 103 1 2147483648 {19,31,43,47,103}) : 5 ≤ l :=
  fuel369501 (hasWitness_derives h)

abbrev Key := ℕ × ℕ × ℕ × ℕ × Finset ℕ

private def required : Finset Key :=
  {(44,103,1,2147483648,({19,31,43,47,103} : Finset ℕ)),
   (43,113,0,4294967296,({31,43,47,103,113} : Finset ℕ)),
   (42,127,0,549755813888,({31,43,47,103,113,127} : Finset ℕ)),
   (43,127,1,274877906944,({19,31,43,47,103,127} : Finset ℕ)),
   (42,151,1,2199023255552,({31,43,47,103,127,151} : Finset ℕ)),
   (41,191,0,140737488355328,({31,43,47,103,127,151,191} : Finset ℕ)),
   (40,751,0,2251799813685248,({31,43,103,127,151,191,751} : Finset ℕ)),
   (41,257,0,4398046511104,({31,47,103,127,151,257} : Finset ℕ)),
   (41,281,0,4398046511104,({31,43,103,127,151,281} : Finset ℕ)),
   (41,383,0,281474976710656,({31,43,47,103,127,151,383} : Finset ℕ)),
   (42,191,0,17592186044416,({19,31,43,47,103,127,191} : Finset ℕ)),
   (43,151,1,17179869184,({31,43,47,103,151} : Finset ℕ))}

/-- Every finite witness containing the registered state contains all twelve distinct states. -/
theorem twelve_required (s : Finset Key) (v369501 : (44,103,1,2147483648,({19,31,43,47,103} : Finset ℕ)) ∈ s)
    (next : ∀ l b c D X, (l+1,b,c,D,X) ∈ s →
      Row (fun b c D X => (l,b,c,D,X) ∈ s) b c D X) : 12 ≤ s.card := by
  obtain ⟨v369504,v369512,v369502⟩ := row369501
    (F:=fun b c D X => (43,b,c,D,X) ∈ s) (next 43 _ _ _ _ v369501)
  have v369503 := row369502
    (F:=fun b c D X => (42,b,c,D,X) ∈ s) (next 42 _ _ _ _ v369502)
  obtain ⟨v369511,v369505⟩ := row369504
    (F:=fun b c D X => (42,b,c,D,X) ∈ s) (next 42 _ _ _ _ v369504)
  obtain ⟨v369506,v369510,v369508,v369509⟩ := row369505
    (F:=fun b c D X => (41,b,c,D,X) ∈ s) (next 41 _ _ _ _ v369505)
  have v369507 := row369506
    (F:=fun b c D X => (40,b,c,D,X) ∈ s) (next 40 _ _ _ _ v369506)
  have incl : required ⊆ s := by
    intro key hk
    simp only [required,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have size : required.card = 12 := by decide +kernel
  simpa only [size] using (Finset.card_le_card incl)

end MathFleet.W406.MinimumTail103
