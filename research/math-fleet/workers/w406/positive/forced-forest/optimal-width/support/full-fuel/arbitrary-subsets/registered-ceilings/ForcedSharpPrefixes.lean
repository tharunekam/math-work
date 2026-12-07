import MathFleet.W406.PricedChildren
import MathFleet.W406.NecessaryCutoff

/-! Mandatory priced steps in TheBarLab's registered prime-127 children. The
initial states and the disjoint-price method are from W43/W36 and W114. -/

namespace MathFleet.W406.FullFuel.ForcedSharpPrefixes
open Finset MathFleet.W114 MathFleet.W406.RegisteredEndpoint MathFleet.W406.ForcedForest
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem cost_nonnegative {b c D z H e : ℕ} {X : Finset ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds b c D X z H e cost rate) : ∀ f ∈ X, 0 ≤ cost f := by
  obtain ⟨_,high,_,_,floor,_,_,_,_⟩ := row
  have den : (0:ℚ) < (H:ℚ)-1 := by
    apply sub_pos.mpr
    exact_mod_cast (show (1:ℕ) < H by omega)
  exact fun f member => (div_nonneg (by norm_num) den.le).trans (floor f member)

private theorem impossible_cut {p : ℕ} {ps : List ℕ} {s : Position} (path : Run s ps)
    (large : ∀ {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ},
      Bounds s.floor s.threes s.scale s.support z H e cost rate → p < z) : ¬ PricedCut p ps := by
  rintro ⟨t, witness, _, ⟨z,H,e,cost,rate,bounds,edges⟩, upper⟩
  have same := witness.evaluates.symm.trans path.evaluates
  subst t
  exact (Nat.not_le_of_gt (large bounds)) (upper z edges)

private theorem p47 : Nat.Prime 47 := by decide +kernel
private theorem p61 : Nat.Prime 61 := by decide +kernel
private theorem p127 : Nat.Prime 127 := by decide +kernel
private theorem p151 : Nat.Prime 151 := by decide +kernel
private theorem p191 : Nat.Prime 191 := by decide +kernel
private theorem p257 : Nat.Prime 257 := by decide +kernel
private theorem p281 : Nat.Prime 281 := by decide +kernel
private theorem p383 : Nat.Prime 383 := by decide +kernel
private theorem p751 : Nat.Prime 751 := by decide +kernel
private theorem p1117 : Nat.Prime 1117 := by decide +kernel
private theorem p1123 : Nat.Prime 1123 := by decide +kernel
private theorem p1531 : Nat.Prime 1531 := by decide +kernel
private theorem p1663 : Nat.Prime 1663 := by decide +kernel
private theorem p1951 : Nat.Prime 1951 := by decide +kernel
private theorem p3061 : Nat.Prime 3061 := by decide +kernel
private theorem p3301 : Nat.Prime 3301 := by decide +kernel
private theorem p4111 : Nat.Prime 4111 := by decide +kernel
private theorem p4831 : Nat.Prime 4831 := by decide +kernel
private theorem p5503 : Nat.Prime 5503 := by decide +kernel
private theorem p6007 : Nat.Prime 6007 := by decide +kernel
private theorem p6121 : Nat.Prime 6121 := by decide +kernel
private theorem p6343 : Nat.Prime 6343 := by decide +kernel
private theorem p8191 : Nat.Prime 8191 := by decide +kernel
private theorem p8221 : Nat.Prime 8221 := by decide +kernel
private theorem p9661 : Nat.Prime 9661 := by decide +kernel
private theorem p9931 : Nat.Prime 9931 := by decide +kernel
private theorem p11467 : Nat.Prime 11467 := by decide +kernel
private theorem p12241 : Nat.Prime 12241 := by decide +kernel
private theorem p15493 : Nat.Prime 15493 := by decide +kernel
private theorem p16381 : Nat.Prime 16381 := by decide +kernel
private theorem p31231 : Nat.Prime 31231 := by decide +kernel
private theorem p131071 : Nat.Prime 131071 := by decide +kernel
private theorem p190753 : Nat.Prime 190753 := by decide +kernel
private theorem p388111 : Nat.Prime 388111 := by decide +kernel
private theorem p572311 : Nat.Prime 572311 := by decide +kernel
private theorem p624727 : Nat.Prime 624727 := by decide +kernel
private theorem p770047 : Nat.Prime 770047 := by decide +kernel
private theorem p1397761 : Nat.Prime 1397761 := by decide +kernel
private theorem p6152191 : Nat.Prime 6152191 := by decide +kernel

private def s0 := start
private def w0 : List Nat := []
private theorem r0 : Run s0 w0 := .root

private def s1 := next s0 47 4 1 (∅ : Finset ℕ)
private def w1 := 47 :: w0
private theorem r1 : Run s1 w1 :=
  .step (k:=4) (j:=1) (U:=∅) r0 p47 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s2 := next s1 61 1 0 ({31} : Finset ℕ)
private def w2 := 61 :: w1
private theorem r2 : Run s2 w2 :=
  .step (k:=1) (j:=0) (U:={31}) r1 p61 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s3 := next s2 127 7 0 (∅ : Finset ℕ)
private def w3 := 127 :: w2
private theorem r3 : Run s3 w3 :=
  .step (k:=7) (j:=0) (U:=∅) r2 p127 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s4 := next s3 151 3 0 ({19} : Finset ℕ)
private def w4 := 151 :: w3
private theorem r4 : Run s4 w4 :=
  .step (k:=3) (j:=0) (U:={19}) r3 p151 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s5 := next s4 191 6 1 (∅ : Finset ℕ)
private def w5 := 191 :: w4
private theorem r5 : Run s5 w5 :=
  .step (k:=6) (j:=1) (U:=∅) r4 p191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s6 := next s5 4831 5 0 ({151} : Finset ℕ)
private def w6 := 4831 :: w5
private theorem r6 : Run s6 w6 :=
  .step (k:=5) (j:=0) (U:={151}) r5 p4831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s7 := next s6 5503 7 0 ({43} : Finset ℕ)
private def w7 := 5503 :: w6
private theorem r7 : Run s7 w7 :=
  .step (k:=7) (j:=0) (U:={43}) r6 p5503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s8 := next s7 8191 13 0 (∅ : Finset ℕ)
private def w8 := 8191 :: w7
private theorem r8 : Run s8 w8 :=
  .step (k:=13) (j:=0) (U:=∅) r7 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s9 := next s4 257 1 1 ({43} : Finset ℕ)
private def w9 := 257 :: w4
private theorem r9 : Run s9 w9 :=
  .step (k:=1) (j:=1) (U:={43}) r4 p257 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s10 := next s9 751 4 0 ({47} : Finset ℕ)
private def w10 := 751 :: w9
private theorem r10 : Run s10 w10 :=
  .step (k:=4) (j:=0) (U:={47}) r9 p751 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s11 := next s10 4111 4 0 ({257} : Finset ℕ)
private def w11 := 4111 :: w10
private theorem r11 : Run s11 w11 :=
  .step (k:=4) (j:=0) (U:={257}) r10 p4111 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s12 := next s11 4831 5 0 ({151} : Finset ℕ)
private def w12 := 4831 :: w11
private theorem r12 : Run s12 w12 :=
  .step (k:=5) (j:=0) (U:={151}) r11 p4831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s13 := next s12 8191 13 0 (∅ : Finset ℕ)
private def w13 := 8191 :: w12
private theorem r13 : Run s13 w13 :=
  .step (k:=13) (j:=0) (U:=∅) r12 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s14 := next s13 8221 1 0 ({4111} : Finset ℕ)
private def w14 := 8221 :: w13
private theorem r14 : Run s14 w14 :=
  .step (k:=1) (j:=0) (U:={4111}) r13 p8221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s15 := next s12 6007 3 0 ({751} : Finset ℕ)
private def w15 := 6007 :: w12
private theorem r15 : Run s15 w15 :=
  .step (k:=3) (j:=0) (U:={751}) r12 p6007 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s16 := next s15 8191 13 0 (∅ : Finset ℕ)
private def w16 := 8191 :: w15
private theorem r16 : Run s16 w16 :=
  .step (k:=13) (j:=0) (U:=∅) r15 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s17 := next s16 8221 1 0 ({4111} : Finset ℕ)
private def w17 := 8221 :: w16
private theorem r17 : Run s17 w17 :=
  .step (k:=1) (j:=0) (U:={4111}) r16 p8221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s18 := next s4 281 1 1 ({47} : Finset ℕ)
private def w18 := 281 :: w4
private theorem r18 : Run s18 w18 :=
  .step (k:=1) (j:=1) (U:={47}) r4 p281 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s19 := next s18 1123 2 0 ({281} : Finset ℕ)
private def w19 := 1123 :: w18
private theorem r19 : Run s19 w19 :=
  .step (k:=2) (j:=0) (U:={281}) r18 p1123 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s20 := next s4 383 7 1 (∅ : Finset ℕ)
private def w20 := 383 :: w4
private theorem r20 : Run s20 w20 :=
  .step (k:=7) (j:=1) (U:=∅) r4 p383 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s21 := next s20 751 4 0 ({47} : Finset ℕ)
private def w21 := 751 :: w20
private theorem r21 : Run s21 w21 :=
  .step (k:=4) (j:=0) (U:={47}) r20 p751 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s22 := next s21 1531 2 0 ({383} : Finset ℕ)
private def w22 := 1531 :: w21
private theorem r22 : Run s22 w22 :=
  .step (k:=2) (j:=0) (U:={383}) r21 p1531 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s23 := next s22 3061 1 0 ({1531} : Finset ℕ)
private def w23 := 3061 :: w22
private theorem r23 : Run s23 w23 :=
  .step (k:=1) (j:=0) (U:={1531}) r22 p3061 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s24 := next s23 4831 5 0 ({151} : Finset ℕ)
private def w24 := 4831 :: w23
private theorem r24 : Run s24 w24 :=
  .step (k:=5) (j:=0) (U:={151}) r23 p4831 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s25 := next s24 5503 7 0 ({43} : Finset ℕ)
private def w25 := 5503 :: w24
private theorem r25 : Run s25 w25 :=
  .step (k:=7) (j:=0) (U:={43}) r24 p5503 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s26 := next s25 6121 1 0 ({3061} : Finset ℕ)
private def w26 := 6121 :: w25
private theorem r26 : Run s26 w26 :=
  .step (k:=1) (j:=0) (U:={3061}) r25 p6121 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def s27 := next s26 8191 13 0 (∅ : Finset ℕ)
private def w27 := 8191 :: w26
private theorem r27 : Run s27 w27 :=
  .step (k:=13) (j:=0) (U:=∅) r26 p8191 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cutoff0 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 191 0 35184372088832 {13,43,47,61,127,151,191} z H e cost rate) : 4831 < z := by
  have tail (small : z ≤ 4831) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 4831) : (2/(6343-1):ℚ) + (2/(388111-1):ℚ) + (2/(5503-1):ℚ) + (2/(770047-1):ℚ) + (2/(4831-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,47,61,127,151,191}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h43 := nonnegative 43 (by decide)
    have h47 := nonnegative 47 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h151 := nonnegative 151 (by decide)
    have h191 := nonnegative 191 (by decide)
    have a6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6343 (Or.inr ⟨13,by decide⟩)
    have a388111 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=388111) (U:={127,191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p388111 (Or.inr ⟨127,by decide⟩)
    have a5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p5503 (Or.inr ⟨43,by decide⟩)
    have a770047 := ForcedPrice.horizonFree (k:=14) (j:=0) (q:=770047) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p770047 (Or.inr ⟨47,by decide⟩)
    have a4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4831 (Or.inr ⟨151,by decide⟩)
    norm_num [Finset.sum_insert] at a6343 a388111 a5503 a770047 a4831 ⊢
      <;> linarith only [h13,h43,h47,h61,h127,h151,h191,a6343,a388111,a5503,a770047,a4831]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff1 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 4831 0 1125899906842624 {13,43,47,61,127,191,4831} z H e cost rate) : 5503 < z := by
  have tail (small : z ≤ 5503) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 5503) : (2/(6343-1):ℚ) + (2/(388111-1):ℚ) + (2/(5503-1):ℚ) + (2/(770047-1):ℚ) + (2/(9661-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,47,61,127,191,4831}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h43 := nonnegative 43 (by decide)
    have h47 := nonnegative 47 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h191 := nonnegative 191 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have a6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6343 (Or.inr ⟨13,by decide⟩)
    have a388111 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=388111) (U:={127,191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p388111 (Or.inr ⟨127,by decide⟩)
    have a5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p5503 (Or.inr ⟨43,by decide⟩)
    have a770047 := ForcedPrice.horizonFree (k:=14) (j:=0) (q:=770047) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p770047 (Or.inr ⟨47,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    norm_num [Finset.sum_insert] at a6343 a388111 a5503 a770047 a9661 ⊢
      <;> linarith only [h13,h43,h47,h61,h127,h191,h4831,a6343,a388111,a5503,a770047,a9661]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff2 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 5503 0 144115188075855872 {13,47,61,127,191,4831,5503} z H e cost rate) : 8191 < z := by
  have tail (small : z ≤ 8191) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 8191) : (2/(9931-1):ℚ) + (2/(11467-1):ℚ) + (2/(1397761-1):ℚ) + (2/(9661-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,47,61,127,191,4831,5503}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h47 := nonnegative 47 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h191 := nonnegative 191 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have h5503 := nonnegative 5503 (by decide)
    have a9931 := ForcedPrice.horizonFree (k:=2) (j:=0) (q:=9931) (U:={13,191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9931 (Or.inr ⟨13,by decide⟩)
    have a11467 := ForcedPrice.horizonFree (k:=2) (j:=0) (q:=11467) (U:={47,61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p11467 (Or.inr ⟨47,by decide⟩)
    have a1397761 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=1397761) (U:={127,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1397761 (Or.inr ⟨127,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    norm_num [Finset.sum_insert] at a9931 a11467 a1397761 a9661 ⊢
      <;> linarith only [h13,h47,h61,h127,h191,h4831,h5503,a9931,a11467,a1397761,a9661]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff3 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 257 0 1099511627776 {13,47,61,127,151,257} z H e cost rate) : 751 < z := by
  have tail (small : z ≤ 751) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 751) : (2/(1663-1):ℚ) + (2/(751-1):ℚ) + (2/(1951-1):ℚ) + (2/(4831-1):ℚ) + (2/(4111-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,47,61,127,151,257}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h47 := nonnegative 47 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h151 := nonnegative 151 (by decide)
    have h257 := nonnegative 257 (by decide)
    have a1663 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=1663) (U:={13})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1663 (Or.inr ⟨13,by decide⟩)
    have a751 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=751) (U:={47})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p751 (Or.inr ⟨47,by decide⟩)
    have a1951 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=1951) (U:={61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1951 (Or.inr ⟨61,by decide⟩)
    have a4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4831 (Or.inr ⟨151,by decide⟩)
    have a4111 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=4111) (U:={257})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4111 (Or.inr ⟨257,by decide⟩)
    norm_num [Finset.sum_insert] at a1663 a751 a1951 a4831 a4111 ⊢
      <;> linarith only [h13,h47,h61,h127,h151,h257,a1663,a751,a1951,a4831,a4111]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff4 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 751 0 17592186044416 {13,61,127,151,257,751} z H e cost rate) : 4111 < z := by
  have tail (small : z ≤ 4111) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 4111) : (2/(6343-1):ℚ) + (2/(4831-1):ℚ) + (2/(4111-1):ℚ) + (2/(6007-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,61,127,151,257,751}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h151 := nonnegative 151 (by decide)
    have h257 := nonnegative 257 (by decide)
    have h751 := nonnegative 751 (by decide)
    have a6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6343 (Or.inr ⟨13,by decide⟩)
    have a4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4831 (Or.inr ⟨151,by decide⟩)
    have a4111 := ForcedPrice.horizonFree (k:=4) (j:=0) (q:=4111) (U:={257})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4111 (Or.inr ⟨257,by decide⟩)
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    norm_num [Finset.sum_insert] at a6343 a4831 a4111 a6007 ⊢
      <;> linarith only [h13,h61,h127,h151,h257,h751,a6343,a4831,a4111,a6007]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff5 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 4111 0 281474976710656 {13,61,127,151,751,4111} z H e cost rate) : 4831 < z := by
  have tail (small : z ≤ 4831) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 4831) : (2/(6343-1):ℚ) + (2/(4831-1):ℚ) + (2/(6007-1):ℚ) + (2/(8221-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,61,127,151,751,4111}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h151 := nonnegative 151 (by decide)
    have h751 := nonnegative 751 (by decide)
    have h4111 := nonnegative 4111 (by decide)
    have a6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6343 (Or.inr ⟨13,by decide⟩)
    have a4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4831 (Or.inr ⟨151,by decide⟩)
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    have a8221 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=8221) (U:={4111})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p8221 (Or.inr ⟨4111,by decide⟩)
    norm_num [Finset.sum_insert] at a6343 a4831 a6007 a8221 ⊢
      <;> linarith only [h13,h61,h127,h151,h751,h4111,a6343,a4831,a6007,a8221]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff6 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 4831 0 9007199254740992 {13,61,127,751,4111,4831} z H e cost rate) : 8191 < z := by
  have tail (small : z ≤ 8191) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 8191) : (2/(15493-1):ℚ) + (2/(6152191-1):ℚ) + (2/(8221-1):ℚ) + (2/(9661-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,61,127,751,4111,4831}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h751 := nonnegative 751 (by decide)
    have h4111 := nonnegative 4111 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have a15493 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=15493) (U:={61,127})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15493 (Or.inr ⟨61,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a8221 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=8221) (U:={4111})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p8221 (Or.inr ⟨4111,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    norm_num [Finset.sum_insert] at a15493 a6152191 a8221 a9661 ⊢
      <;> linarith only [h13,h61,h127,h751,h4111,h4831,a15493,a6152191,a8221,a9661]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff7 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 8191 0 73786976294838206464 {13,61,127,751,4111,4831,8191} z H e cost rate) : 8221 < z := by
  have tail (small : z ≤ 8221) : (8/(3*((2:ℚ)^17-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=17) row (le_trans small (by decide +kernel)) p131071 (by decide +kernel)
  have charge (small : z ≤ 8221) : (2/(15493-1):ℚ) + (2/(6152191-1):ℚ) + (2/(8221-1):ℚ) + (2/(9661-1):ℚ) + (2/(16381-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,61,127,751,4111,4831,8191}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h751 := nonnegative 751 (by decide)
    have h4111 := nonnegative 4111 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have h8191 := nonnegative 8191 (by decide)
    have a15493 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=15493) (U:={61,127})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15493 (Or.inr ⟨61,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a8221 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=8221) (U:={4111})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p8221 (Or.inr ⟨4111,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    have a16381 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=16381) (U:={8191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16381 (Or.inr ⟨8191,by decide⟩)
    norm_num [Finset.sum_insert] at a15493 a6152191 a8221 a9661 a16381 ⊢
      <;> linarith only [h13,h61,h127,h751,h4111,h4831,h8191,a15493,a6152191,a8221,a9661,a16381]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff8 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 4831 0 9007199254740992 {13,61,127,751,4111,4831} z H e cost rate) : 6007 < z := by
  have tail (small : z ≤ 6007) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 6007) : (2/(6343-1):ℚ) + (2/(6007-1):ℚ) + (2/(8221-1):ℚ) + (2/(9661-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,61,127,751,4111,4831}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h751 := nonnegative 751 (by decide)
    have h4111 := nonnegative 4111 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have a6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6343 (Or.inr ⟨13,by decide⟩)
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    have a8221 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=8221) (U:={4111})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p8221 (Or.inr ⟨4111,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    norm_num [Finset.sum_insert] at a6343 a6007 a8221 a9661 ⊢
      <;> linarith only [h13,h61,h127,h751,h4111,h4831,a6343,a6007,a8221,a9661]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff9 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 6007 0 72057594037927936 {13,61,127,4111,4831,6007} z H e cost rate) : 8191 < z := by
  have tail (small : z ≤ 8191) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 8191) : (2/(15493-1):ℚ) + (2/(624727-1):ℚ) + (2/(8221-1):ℚ) + (2/(9661-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,61,127,4111,4831,6007}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h4111 := nonnegative 4111 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have h6007 := nonnegative 6007 (by decide)
    have a15493 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=15493) (U:={61,127})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15493 (Or.inr ⟨61,by decide⟩)
    have a624727 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=624727) (U:={13,6007})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p624727 (Or.inr ⟨13,by decide⟩)
    have a8221 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=8221) (U:={4111})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p8221 (Or.inr ⟨4111,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    norm_num [Finset.sum_insert] at a15493 a624727 a8221 a9661 ⊢
      <;> linarith only [h13,h61,h127,h4111,h4831,h6007,a15493,a624727,a8221,a9661]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff10 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 8191 0 590295810358705651712 {13,61,127,4111,4831,6007,8191} z H e cost rate) : 8221 < z := by
  have tail (small : z ≤ 8221) : (8/(3*((2:ℚ)^17-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=17) row (le_trans small (by decide +kernel)) p131071 (by decide +kernel)
  have charge (small : z ≤ 8221) : (2/(15493-1):ℚ) + (2/(624727-1):ℚ) + (2/(8221-1):ℚ) + (2/(9661-1):ℚ) + (2/(16381-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,61,127,4111,4831,6007,8191}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h4111 := nonnegative 4111 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have h6007 := nonnegative 6007 (by decide)
    have h8191 := nonnegative 8191 (by decide)
    have a15493 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=15493) (U:={61,127})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15493 (Or.inr ⟨61,by decide⟩)
    have a624727 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=624727) (U:={13,6007})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p624727 (Or.inr ⟨13,by decide⟩)
    have a8221 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=8221) (U:={4111})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p8221 (Or.inr ⟨4111,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    have a16381 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=16381) (U:={8191})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p16381 (Or.inr ⟨8191,by decide⟩)
    norm_num [Finset.sum_insert] at a15493 a624727 a8221 a9661 a16381 ⊢
      <;> linarith only [h13,h61,h127,h4111,h4831,h6007,h8191,a15493,a624727,a8221,a9661,a16381]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff11 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 281 0 1099511627776 {13,43,61,127,151,281} z H e cost rate) : 1123 < z := by
  have tail (small : z ≤ 1123) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 1123) : (2/(1663-1):ℚ) + (2/(5503-1):ℚ) + (2/(1951-1):ℚ) + (2/(4831-1):ℚ) + (2/(1123-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,61,127,151,281}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h43 := nonnegative 43 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h151 := nonnegative 151 (by decide)
    have h281 := nonnegative 281 (by decide)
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
    have a1123 := ForcedPrice.horizonFree (k:=2) (j:=0) (q:=1123) (U:={281})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1123 (Or.inr ⟨281,by decide⟩)
    norm_num [Finset.sum_insert] at a1663 a5503 a1951 a4831 a1123 ⊢
      <;> linarith only [h13,h43,h61,h127,h151,h281,a1663,a5503,a1951,a4831,a1123]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff12 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 383 0 70368744177664 {13,43,47,61,127,151,383} z H e cost rate) : 751 < z := by
  have tail (small : z ≤ 751) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 751) : (2/(1117-1):ℚ) + (2/(751-1):ℚ) + (2/(1951-1):ℚ) + (2/(4831-1):ℚ) + (2/(1531-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,47,61,127,151,383}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h43 := nonnegative 43 (by decide)
    have h47 := nonnegative 47 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h151 := nonnegative 151 (by decide)
    have h383 := nonnegative 383 (by decide)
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
    have a1531 := ForcedPrice.horizonFree (k:=2) (j:=0) (q:=1531) (U:={383})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p1531 (Or.inr ⟨383,by decide⟩)
    norm_num [Finset.sum_insert] at a1117 a751 a1951 a4831 a1531 ⊢
      <;> linarith only [h13,h43,h47,h61,h127,h151,h383,a1117,a751,a1951,a4831,a1531]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff13 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 751 0 1125899906842624 {13,43,61,127,151,383,751} z H e cost rate) : 1531 < z := by
  have tail (small : z ≤ 1531) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 1531) : (2/(1663-1):ℚ) + (2/(5503-1):ℚ) + (2/(1951-1):ℚ) + (2/(4831-1):ℚ) + (2/(1531-1):ℚ) + (2/(6007-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,61,127,151,383,751}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h43 := nonnegative 43 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h151 := nonnegative 151 (by decide)
    have h383 := nonnegative 383 (by decide)
    have h751 := nonnegative 751 (by decide)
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
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    norm_num [Finset.sum_insert] at a1663 a5503 a1951 a4831 a1531 a6007 ⊢
      <;> linarith only [h13,h43,h61,h127,h151,h383,h751,a1663,a5503,a1951,a4831,a1531,a6007]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff14 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 1531 0 4503599627370496 {13,43,61,127,151,751,1531} z H e cost rate) : 3061 < z := by
  have tail (small : z ≤ 3061) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 3061) : (2/(3301-1):ℚ) + (2/(5503-1):ℚ) + (2/(31231-1):ℚ) + (2/(4831-1):ℚ) + (2/(6007-1):ℚ) + (2/(3061-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,61,127,151,751,1531}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h43 := nonnegative 43 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h151 := nonnegative 151 (by decide)
    have h751 := nonnegative 751 (by decide)
    have h1531 := nonnegative 1531 (by decide)
    have a3301 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3301) (U:={13,127})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p3301 (Or.inr ⟨13,by decide⟩)
    have a5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p5503 (Or.inr ⟨43,by decide⟩)
    have a31231 := ForcedPrice.horizonFree (k:=9) (j:=0) (q:=31231) (U:={61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p31231 (Or.inr ⟨61,by decide⟩)
    have a4831 := ForcedPrice.horizonFree (k:=5) (j:=0) (q:=4831) (U:={151})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p4831 (Or.inr ⟨151,by decide⟩)
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    have a3061 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=3061) (U:={1531})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p3061 (Or.inr ⟨1531,by decide⟩)
    norm_num [Finset.sum_insert] at a3301 a5503 a31231 a4831 a6007 a3061 ⊢
      <;> linarith only [h13,h43,h61,h127,h151,h751,h1531,a3301,a5503,a31231,a4831,a6007,a3061]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff15 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 3061 0 9007199254740992 {13,43,61,127,151,751,3061} z H e cost rate) : 4831 < z := by
  have tail (small : z ≤ 4831) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 4831) : (2/(6343-1):ℚ) + (2/(5503-1):ℚ) + (2/(4831-1):ℚ) + (2/(6007-1):ℚ) + (2/(6121-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,61,127,151,751,3061}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h43 := nonnegative 43 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h151 := nonnegative 151 (by decide)
    have h751 := nonnegative 751 (by decide)
    have h3061 := nonnegative 3061 (by decide)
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
    have a6121 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=6121) (U:={3061})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6121 (Or.inr ⟨3061,by decide⟩)
    norm_num [Finset.sum_insert] at a6343 a5503 a4831 a6007 a6121 ⊢
      <;> linarith only [h13,h43,h61,h127,h151,h751,h3061,a6343,a5503,a4831,a6007,a6121]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff16 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 4831 0 288230376151711744 {13,43,61,127,751,3061,4831} z H e cost rate) : 5503 < z := by
  have tail (small : z ≤ 5503) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 5503) : (2/(6343-1):ℚ) + (2/(5503-1):ℚ) + (2/(6007-1):ℚ) + (2/(6121-1):ℚ) + (2/(9661-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,43,61,127,751,3061,4831}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h43 := nonnegative 43 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h751 := nonnegative 751 (by decide)
    have h3061 := nonnegative 3061 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have a6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6343 (Or.inr ⟨13,by decide⟩)
    have a5503 := ForcedPrice.horizonFree (k:=7) (j:=0) (q:=5503) (U:={43})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p5503 (Or.inr ⟨43,by decide⟩)
    have a6007 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6007) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6007 (Or.inr ⟨751,by decide⟩)
    have a6121 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=6121) (U:={3061})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6121 (Or.inr ⟨3061,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    norm_num [Finset.sum_insert] at a6343 a5503 a6007 a6121 a9661 ⊢
      <;> linarith only [h13,h43,h61,h127,h751,h3061,h4831,a6343,a5503,a6007,a6121,a9661]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff17 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 5503 0 36893488147419103232 {13,61,127,751,3061,4831,5503} z H e cost rate) : 6121 < z := by
  have tail (small : z ≤ 6121) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 6121) : (2/(6343-1):ℚ) + (2/(190753-1):ℚ) + (2/(6121-1):ℚ) + (2/(9661-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,61,127,751,3061,4831,5503}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h751 := nonnegative 751 (by decide)
    have h3061 := nonnegative 3061 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have h5503 := nonnegative 5503 (by decide)
    have a6343 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=6343) (U:={13,61})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6343 (Or.inr ⟨13,by decide⟩)
    have a190753 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=190753) (U:={127,751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p190753 (Or.inr ⟨127,by decide⟩)
    have a6121 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=6121) (U:={3061})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6121 (Or.inr ⟨3061,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    norm_num [Finset.sum_insert] at a6343 a190753 a6121 a9661 ⊢
      <;> linarith only [h13,h61,h127,h751,h3061,h4831,h5503,a6343,a190753,a6121,a9661]
  exact cutoffFromBudget row tail charge (by decide +kernel)

theorem cutoff18 {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 6121 0 73786976294838206464 {13,61,127,751,4831,5503,6121} z H e cost rate) : 8191 < z := by
  have tail (small : z ≤ 8191) : (8/(3*((2:ℚ)^13-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=
    mersennePrice (m:=13) row (le_trans small (by decide +kernel)) p8191 (by decide +kernel)
  have charge (small : z ≤ 8191) : (2/(15493-1):ℚ) + (2/(572311-1):ℚ) + (2/(6152191-1):ℚ) + (2/(9661-1):ℚ) + (2/(12241-1):ℚ) ≤ (0:ℚ)*rate + ∑ f∈({13,61,127,751,4831,5503,6121}:Finset ℕ),cost f := by
    have nonnegative := cost_nonnegative row
    have h13 := nonnegative 13 (by decide)
    have h61 := nonnegative 61 (by decide)
    have h127 := nonnegative 127 (by decide)
    have h751 := nonnegative 751 (by decide)
    have h4831 := nonnegative 4831 (by decide)
    have h5503 := nonnegative 5503 (by decide)
    have h6121 := nonnegative 6121 (by decide)
    have a15493 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=15493) (U:={61,127})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p15493 (Or.inr ⟨61,by decide⟩)
    have a572311 := ForcedPrice.horizonFree (k:=3) (j:=0) (q:=572311) (U:={13,5503})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p572311 (Or.inr ⟨13,by decide⟩)
    have a6152191 := ForcedPrice.horizonFree (k:=13) (j:=0) (q:=6152191) (U:={751})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p6152191 (Or.inr ⟨751,by decide⟩)
    have a9661 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=9661) (U:={4831})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p9661 (Or.inr ⟨4831,by decide⟩)
    have a12241 := ForcedPrice.horizonFree (k:=1) (j:=0) (q:=12241) (U:={6121})
      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))
      p12241 (Or.inr ⟨6121,by decide⟩)
    norm_num [Finset.sum_insert] at a15493 a572311 a6152191 a9661 a12241 ⊢
      <;> linarith only [h13,h61,h127,h751,h4831,h5503,h6121,a15493,a572311,a6152191,a9661,a12241]
  exact cutoffFromBudget row tail charge (by decide +kernel)

private theorem excluded0 : ¬ PricedCut 4831 w5 := by
  apply impossible_cut r5
  intro z H e cost rate row
  have factors : s5.support = ({13,43,47,61,127,151,191} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff0 row

private theorem excluded1 : ¬ PricedCut 5503 w6 := by
  apply impossible_cut r6
  intro z H e cost rate row
  have factors : s6.support = ({13,43,47,61,127,191,4831} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff1 row

private theorem excluded2 : ¬ PricedCut 8191 w7 := by
  apply impossible_cut r7
  intro z H e cost rate row
  have factors : s7.support = ({13,47,61,127,191,4831,5503} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff2 row

private theorem excluded3 : ¬ PricedCut 751 w9 := by
  apply impossible_cut r9
  intro z H e cost rate row
  have factors : s9.support = ({13,47,61,127,151,257} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff3 row

private theorem excluded4 : ¬ PricedCut 4111 w10 := by
  apply impossible_cut r10
  intro z H e cost rate row
  have factors : s10.support = ({13,61,127,151,257,751} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff4 row

private theorem excluded5 : ¬ PricedCut 4831 w11 := by
  apply impossible_cut r11
  intro z H e cost rate row
  have factors : s11.support = ({13,61,127,151,751,4111} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff5 row

private theorem excluded6 : ¬ PricedCut 8191 w12 := by
  apply impossible_cut r12
  intro z H e cost rate row
  have factors : s12.support = ({13,61,127,751,4111,4831} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff6 row

private theorem excluded7 : ¬ PricedCut 8221 w13 := by
  apply impossible_cut r13
  intro z H e cost rate row
  have factors : s13.support = ({13,61,127,751,4111,4831,8191} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff7 row

private theorem excluded8 : ¬ PricedCut 6007 w12 := by
  apply impossible_cut r12
  intro z H e cost rate row
  have factors : s12.support = ({13,61,127,751,4111,4831} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff8 row

private theorem excluded9 : ¬ PricedCut 8191 w15 := by
  apply impossible_cut r15
  intro z H e cost rate row
  have factors : s15.support = ({13,61,127,4111,4831,6007} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff9 row

private theorem excluded10 : ¬ PricedCut 8221 w16 := by
  apply impossible_cut r16
  intro z H e cost rate row
  have factors : s16.support = ({13,61,127,4111,4831,6007,8191} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff10 row

private theorem excluded11 : ¬ PricedCut 1123 w18 := by
  apply impossible_cut r18
  intro z H e cost rate row
  have factors : s18.support = ({13,43,61,127,151,281} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff11 row

private theorem excluded12 : ¬ PricedCut 751 w20 := by
  apply impossible_cut r20
  intro z H e cost rate row
  have factors : s20.support = ({13,43,47,61,127,151,383} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff12 row

private theorem excluded13 : ¬ PricedCut 1531 w21 := by
  apply impossible_cut r21
  intro z H e cost rate row
  have factors : s21.support = ({13,43,61,127,151,383,751} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff13 row

private theorem excluded14 : ¬ PricedCut 3061 w22 := by
  apply impossible_cut r22
  intro z H e cost rate row
  have factors : s22.support = ({13,43,61,127,151,751,1531} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff14 row

private theorem excluded15 : ¬ PricedCut 4831 w23 := by
  apply impossible_cut r23
  intro z H e cost rate row
  have factors : s23.support = ({13,43,61,127,151,751,3061} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff15 row

private theorem excluded16 : ¬ PricedCut 5503 w24 := by
  apply impossible_cut r24
  intro z H e cost rate row
  have factors : s24.support = ({13,43,61,127,751,3061,4831} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff16 row

private theorem excluded17 : ¬ PricedCut 6121 w25 := by
  apply impossible_cut r25
  intro z H e cost rate row
  have factors : s25.support = ({13,61,127,751,3061,4831,5503} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff17 row

private theorem excluded18 : ¬ PricedCut 8191 w26 := by
  apply impossible_cut r26
  intro z H e cost rate row
  have factors : s26.support = ({13,61,127,751,4831,5503,6121} : Finset ℕ) := by decide +kernel
  rw [factors] at row
  exact cutoff18 row

private theorem retain_later {base old : List Nat} {test : Nat → List Nat → Prop}
    (clear : ¬ WithinTail base test old) : ∀ {rest : List Nat},
    WithinTail base test (rest ++ old) → WithinTail (old ++ base) test rest := by
  intro rest
  induction rest with
  | nil => exact fun hit => (clear hit).elim
  | cons p ps ih =>
    intro hit
    rcases hit with here | later
    · exact Or.inl (by simpa only [List.append_assoc] using here)
    · exact Or.inr (ih later)

def first191_3 : List Nat := [8191,5503,4831]
def tails191_3 : List (List Nat) := SharpChildren.words191.filterMap (fun word =>
  if word.drop 38 = first191_3 then some (word.take 38) else none)

theorem inventory191_3 : tails191_3.length = 4 ∧ tails191_3.Nodup ∧
    tails191_3.all (fun rest => decide ((rest ++ first191_3) ∈ SharpChildren.words191)) = true := by
  decide +kernel

private theorem noCut191_3 : ¬ WithinTail SharpChildren.prefix191 PricedCut first191_3 := by
  intro hit
  rcases hit with here | hit
  · exact excluded2 here
  rcases hit with here | hit
  · exact excluded1 here
  rcases hit with here | hit
  · exact excluded0 here
  exact hit

/-- Every witness forces a later priced cutoff on all 4 listed histories. -/
theorem priced_after191_3 (witness : HasWitness 41 191 0 35184372088832 ({13,43,47,61,127,151,191} : Finset Nat))
    {rest : List Nat} (member : rest ∈ tails191_3) :
    WithinTail (first191_3 ++ SharpChildren.prefix191) PricedCut rest := by
  have selected := List.all_eq_true.mp inventory191_3.2.2 rest member
  have full : rest ++ first191_3 ∈ SharpChildren.words191 := of_decide_eq_true selected
  exact retain_later noCut191_3 (SharpChildren.priced191 witness full)

#print axioms inventory191_3
#print axioms priced_after191_3

def first257_5 : List Nat := [8221,8191,4831,4111,751]
def tails257_5 : List (List Nat) := SharpChildren.words257.filterMap (fun word =>
  if word.drop 36 = first257_5 then some (word.take 36) else none)

theorem inventory257_5 : tails257_5.length = 16 ∧ tails257_5.Nodup ∧
    tails257_5.all (fun rest => decide ((rest ++ first257_5) ∈ SharpChildren.words257)) = true := by
  decide +kernel

private theorem noCut257_5 : ¬ WithinTail SharpChildren.prefix257 PricedCut first257_5 := by
  intro hit
  rcases hit with here | hit
  · exact excluded7 here
  rcases hit with here | hit
  · exact excluded6 here
  rcases hit with here | hit
  · exact excluded5 here
  rcases hit with here | hit
  · exact excluded4 here
  rcases hit with here | hit
  · exact excluded3 here
  exact hit

/-- Every witness forces a later priced cutoff on all 16 listed histories. -/
theorem priced_after257_5 (witness : HasWitness 41 257 0 1099511627776 ({13,47,61,127,151,257} : Finset Nat))
    {rest : List Nat} (member : rest ∈ tails257_5) :
    WithinTail (first257_5 ++ SharpChildren.prefix257) PricedCut rest := by
  have selected := List.all_eq_true.mp inventory257_5.2.2 rest member
  have full : rest ++ first257_5 ∈ SharpChildren.words257 := of_decide_eq_true selected
  exact retain_later noCut257_5 (SharpChildren.priced257 witness full)

#print axioms inventory257_5
#print axioms priced_after257_5

def first257_6 : List Nat := [8221,8191,6007,4831,4111,751]
def tails257_6 : List (List Nat) := SharpChildren.words257.filterMap (fun word =>
  if word.drop 35 = first257_6 then some (word.take 35) else none)

theorem inventory257_6 : tails257_6.length = 4 ∧ tails257_6.Nodup ∧
    tails257_6.all (fun rest => decide ((rest ++ first257_6) ∈ SharpChildren.words257)) = true := by
  decide +kernel

private theorem noCut257_6 : ¬ WithinTail SharpChildren.prefix257 PricedCut first257_6 := by
  intro hit
  rcases hit with here | hit
  · exact excluded10 here
  rcases hit with here | hit
  · exact excluded9 here
  rcases hit with here | hit
  · exact excluded8 here
  rcases hit with here | hit
  · exact excluded5 here
  rcases hit with here | hit
  · exact excluded4 here
  rcases hit with here | hit
  · exact excluded3 here
  exact hit

/-- Every witness forces a later priced cutoff on all 4 listed histories. -/
theorem priced_after257_6 (witness : HasWitness 41 257 0 1099511627776 ({13,47,61,127,151,257} : Finset Nat))
    {rest : List Nat} (member : rest ∈ tails257_6) :
    WithinTail (first257_6 ++ SharpChildren.prefix257) PricedCut rest := by
  have selected := List.all_eq_true.mp inventory257_6.2.2 rest member
  have full : rest ++ first257_6 ∈ SharpChildren.words257 := of_decide_eq_true selected
  exact retain_later noCut257_6 (SharpChildren.priced257 witness full)

#print axioms inventory257_6
#print axioms priced_after257_6

def first281_1 : List Nat := [1123]
def tails281_1 : List (List Nat) := SharpChildren.words281.filterMap (fun word =>
  if word.drop 40 = first281_1 then some (word.take 40) else none)

theorem inventory281_1 : tails281_1.length = 4 ∧ tails281_1.Nodup ∧
    tails281_1.all (fun rest => decide ((rest ++ first281_1) ∈ SharpChildren.words281)) = true := by
  decide +kernel

private theorem noCut281_1 : ¬ WithinTail SharpChildren.prefix281 PricedCut first281_1 := by
  intro hit
  rcases hit with here | hit
  · exact excluded11 here
  exact hit

/-- Every witness forces a later priced cutoff on all 4 listed histories. -/
theorem priced_after281_1 (witness : HasWitness 41 281 0 1099511627776 ({13,43,61,127,151,281} : Finset Nat))
    {rest : List Nat} (member : rest ∈ tails281_1) :
    WithinTail (first281_1 ++ SharpChildren.prefix281) PricedCut rest := by
  have selected := List.all_eq_true.mp inventory281_1.2.2 rest member
  have full : rest ++ first281_1 ∈ SharpChildren.words281 := of_decide_eq_true selected
  exact retain_later noCut281_1 (SharpChildren.priced281 witness full)

#print axioms inventory281_1
#print axioms priced_after281_1

def first383_7 : List Nat := [8191,6121,5503,4831,3061,1531,751]
def tails383_7 : List (List Nat) := SharpChildren.words383.filterMap (fun word =>
  if word.drop 34 = first383_7 then some (word.take 34) else none)

theorem inventory383_7 : tails383_7.length = 9 ∧ tails383_7.Nodup ∧
    tails383_7.all (fun rest => decide ((rest ++ first383_7) ∈ SharpChildren.words383)) = true := by
  decide +kernel

private theorem noCut383_7 : ¬ WithinTail SharpChildren.prefix383 PricedCut first383_7 := by
  intro hit
  rcases hit with here | hit
  · exact excluded18 here
  rcases hit with here | hit
  · exact excluded17 here
  rcases hit with here | hit
  · exact excluded16 here
  rcases hit with here | hit
  · exact excluded15 here
  rcases hit with here | hit
  · exact excluded14 here
  rcases hit with here | hit
  · exact excluded13 here
  rcases hit with here | hit
  · exact excluded12 here
  exact hit

/-- Every witness forces a later priced cutoff on all 9 listed histories. -/
theorem priced_after383_7 (witness : HasWitness 41 383 0 70368744177664 ({13,43,47,61,127,151,383} : Finset Nat))
    {rest : List Nat} (member : rest ∈ tails383_7) :
    WithinTail (first383_7 ++ SharpChildren.prefix383) PricedCut rest := by
  have selected := List.all_eq_true.mp inventory383_7.2.2 rest member
  have full : rest ++ first383_7 ∈ SharpChildren.words383 := of_decide_eq_true selected
  exact retain_later noCut383_7 (SharpChildren.priced383 witness full)

#print axioms inventory383_7
#print axioms priced_after383_7

end MathFleet.W406.FullFuel.ForcedSharpPrefixes
