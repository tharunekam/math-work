import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-! A finite witness for the prime-103 child of the prime-47 reduction.
TheBarLab provided the registered recurrence. W43 and W36 supplied the search
and W114 the initial state certificates. Each displayed price is checked
against the original recurrence, with every successor in the stated family. -/

open Finset

namespace MathFleet.W406.CompactTail103

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l = 44 ∧ b = 103 ∧ c = 1 ∧ D = 2147483648 ∧ X = {19,31,43,47,103}) ∨
  (l = 43 ∧ b = 113 ∧ c = 0 ∧ D = 4294967296 ∧ X = {31,43,47,103,113}) ∨
  (l = 42 ∧ b = 127 ∧ c = 0 ∧ D = 549755813888 ∧ X = {31,43,47,103,113,127}) ∨
  (l = 43 ∧ b = 127 ∧ c = 1 ∧ D = 274877906944 ∧ X = {19,31,43,47,103,127}) ∨
  (l = 42 ∧ b = 151 ∧ c = 1 ∧ D = 2199023255552 ∧ X = {31,43,47,103,127,151}) ∨
  (l = 41 ∧ b = 191 ∧ c = 0 ∧ D = 140737488355328 ∧ X = {31,43,47,103,127,151,191}) ∨
  (l = 40 ∧ b = 751 ∧ c = 0 ∧ D = 2251799813685248 ∧ X = {31,43,103,127,151,191,751}) ∨
  (l = 41 ∧ b = 257 ∧ c = 0 ∧ D = 4398046511104 ∧ X = {31,47,103,127,151,257}) ∨
  (l = 41 ∧ b = 281 ∧ c = 0 ∧ D = 4398046511104 ∧ X = {31,43,103,127,151,281}) ∨
  (l = 41 ∧ b = 383 ∧ c = 0 ∧ D = 281474976710656 ∧ X = {31,43,47,103,127,151,383}) ∨
  (l = 42 ∧ b = 191 ∧ c = 0 ∧ D = 17592186044416 ∧ X = {19,31,43,47,103,127,191}) ∨
  (l = 43 ∧ b = 151 ∧ c = 1 ∧ D = 17179869184 ∧ X = {31,43,47,103,151})

private abbrev requiredRow (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   family l y (c-j.val) (D*2^k.val) (insert y (X \ U))



private abbrev slice (X : Finset ℕ) (P : Finset ℕ → Prop) (d : DecidablePred P) :=
  (X.powerset.filter (fun U => @decide (P U) (d U) = false)).card = 0

private theorem ofSlice (X : Finset ℕ) (P : Finset ℕ → Prop) (d : DecidablePred P)
    (passed : slice X P d) : ∀ U ∈ X.powerset, P U := by
  intro U member
  have ht : @decide (P U) (d U) = true := by
    cases h : @decide (P U) (d U) with
    | true => rfl
    | false =>
      have hit : U ∈ X.powerset.filter (fun u => @decide (P u) (d u) = false) :=
        Finset.mem_filter.mpr ⟨member,h⟩
      exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,hit⟩)) passed)
  exact @of_decide_eq_true _ (d U) ht

private abbrev entry (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
private abbrev specialCase (b z H j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry 1 j U
  1 ≤ j → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime
private abbrev priceCase (z H : ℕ) (cost : ℕ → ℚ) (rate : ℚ) (k j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry k j U
  1 ≤ k → z ≤ q → q ≤ H → q.Prime → j≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j:ℚ)*rate+∑f∈U,cost f
private abbrev edgeCase (l b c D : ℕ) (X : Finset ℕ) (z k j : ℕ) (U : Finset ℕ) : Prop :=
  let y:=entry k j U
  1 ≤ k → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
    family l y (c-j) (D*2^k) (insert y (X \ U))

private abbrev xs0 : Finset ℕ := {19,31,43,47,103}
private abbrev cost0 : ℕ → ℚ := fun f => ((if f = 19 then 4 else 3) : ℚ) / 1024
private abbrev rate0 : ℚ := 11/1024

private noncomputable def cert0_special_0_0 : PLift (slice xs0 (specialCase 103 152 705 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_special_0_1 : PLift (slice xs0 (specialCase 103 152 705 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_special_0_2 : PLift (slice xs0 (specialCase 103 152 705 2) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special0 : ∀ j : Fin 3, ∀ U∈xs0.powerset, specialCase 103 152 705 j U :=
  (Fin.cases (ofSlice xs0 (specialCase 103 152 705 0) (fun _ => inferInstance) cert0_special_0_0.down) (Fin.cases (ofSlice xs0 (specialCase 103 152 705 1) (fun _ => inferInstance) cert0_special_0_1.down) (Fin.cases (ofSlice xs0 (specialCase 103 152 705 2) (fun _ => inferInstance) cert0_special_0_2.down) (fun i => Fin.elim0 i))))

private noncomputable def cert0_price_0_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_0_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 0 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_1_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_1_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 1 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_2_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_2_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 2 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_3_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_3_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 3 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_4_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_4_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 4 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_5_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_5_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 5 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_6_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_6_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 6 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_7_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_7_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 7 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_8_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_8_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 8 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_9_0 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_price_9_1 : PLift (slice xs0 (priceCase 152 705 cost0 rate0 9 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price0 : ∀ k : Fin 10, ∀ j : Fin 2, ∀ U∈xs0.powerset, priceCase 152 705 cost0 rate0 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 0 0) (fun _ => inferInstance) cert0_price_0_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 0 1) (fun _ => inferInstance) cert0_price_0_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 1 0) (fun _ => inferInstance) cert0_price_1_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 1 1) (fun _ => inferInstance) cert0_price_1_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 2 0) (fun _ => inferInstance) cert0_price_2_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 2 1) (fun _ => inferInstance) cert0_price_2_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 3 0) (fun _ => inferInstance) cert0_price_3_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 3 1) (fun _ => inferInstance) cert0_price_3_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 4 0) (fun _ => inferInstance) cert0_price_4_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 4 1) (fun _ => inferInstance) cert0_price_4_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 5 0) (fun _ => inferInstance) cert0_price_5_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 5 1) (fun _ => inferInstance) cert0_price_5_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 6 0) (fun _ => inferInstance) cert0_price_6_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 6 1) (fun _ => inferInstance) cert0_price_6_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 7 0) (fun _ => inferInstance) cert0_price_7_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 7 1) (fun _ => inferInstance) cert0_price_7_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 8 0) (fun _ => inferInstance) cert0_price_8_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 8 1) (fun _ => inferInstance) cert0_price_8_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 9 0) (fun _ => inferInstance) cert0_price_9_0.down) (Fin.cases (ofSlice xs0 (priceCase 152 705 cost0 rate0 9 1) (fun _ => inferInstance) cert0_price_9_1.down) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i)))))))))))

private noncomputable def cert0_edge_0_0 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_0_1 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 0 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_1_0 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_1_1 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 1 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_2_0 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_2_1 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 2 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_3_0 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_3_1 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 3 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_4_0 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_4_1 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 4 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_5_0 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_5_1 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 5 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_6_0 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_6_1 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 6 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_7_0 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert0_edge_7_1 : PLift (slice xs0 (edgeCase 43 103 1 2147483648 xs0 152 7 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem edge0 : ∀ k : Fin 8, ∀ j : Fin 2, ∀ U∈xs0.powerset, edgeCase 43 103 1 2147483648 xs0 152 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 0 0) (fun _ => inferInstance) cert0_edge_0_0.down) (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 0 1) (fun _ => inferInstance) cert0_edge_0_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 1 0) (fun _ => inferInstance) cert0_edge_1_0.down) (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 1 1) (fun _ => inferInstance) cert0_edge_1_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 2 0) (fun _ => inferInstance) cert0_edge_2_0.down) (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 2 1) (fun _ => inferInstance) cert0_edge_2_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 3 0) (fun _ => inferInstance) cert0_edge_3_0.down) (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 3 1) (fun _ => inferInstance) cert0_edge_3_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 4 0) (fun _ => inferInstance) cert0_edge_4_0.down) (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 4 1) (fun _ => inferInstance) cert0_edge_4_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 5 0) (fun _ => inferInstance) cert0_edge_5_0.down) (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 5 1) (fun _ => inferInstance) cert0_edge_5_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 6 0) (fun _ => inferInstance) cert0_edge_6_0.down) (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 6 1) (fun _ => inferInstance) cert0_edge_6_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 7 0) (fun _ => inferInstance) cert0_edge_7_0.down) (Fin.cases (ofSlice xs0 (edgeCase 43 103 1 2147483648 xs0 152 7 1) (fun _ => inferInstance) cert0_edge_7_1.down) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i)))))))))

private noncomputable def checkedAt369501 : PLift (requiredRow 43 103 1 2147483648 xs0) := ⟨by
  refine Or.inr ⟨152,705,13,cost0,rate0,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special0,
    price0,
    by decide +kernel,
    edge0⟩⟩

private abbrev xs1 : Finset ℕ := {31,43,47,103,113}
private abbrev cost1 : ℕ → ℚ := fun _ => (7/2048 : ℚ)
private abbrev rate1 : ℚ := 7/2048

private noncomputable def cert1_special_0_0 : PLift (slice xs1 (specialCase 113 128 626 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_special_0_1 : PLift (slice xs1 (specialCase 113 128 626 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special1 : ∀ j : Fin 2, ∀ U∈xs1.powerset, specialCase 113 128 626 j U :=
  (Fin.cases (ofSlice xs1 (specialCase 113 128 626 0) (fun _ => inferInstance) cert1_special_0_0.down) (Fin.cases (ofSlice xs1 (specialCase 113 128 626 1) (fun _ => inferInstance) cert1_special_0_1.down) (fun i => Fin.elim0 i)))

private noncomputable def cert1_price_0_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_price_1_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_price_2_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_price_3_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_price_4_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_price_5_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_price_6_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_price_7_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_price_8_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_price_9_0 : PLift (slice xs1 (priceCase 128 626 cost1 rate1 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price1 : ∀ k : Fin 10, ∀ j : Fin 1, ∀ U∈xs1.powerset, priceCase 128 626 cost1 rate1 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 0 0) (fun _ => inferInstance) cert1_price_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 1 0) (fun _ => inferInstance) cert1_price_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 2 0) (fun _ => inferInstance) cert1_price_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 3 0) (fun _ => inferInstance) cert1_price_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 4 0) (fun _ => inferInstance) cert1_price_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 5 0) (fun _ => inferInstance) cert1_price_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 6 0) (fun _ => inferInstance) cert1_price_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 7 0) (fun _ => inferInstance) cert1_price_7_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 8 0) (fun _ => inferInstance) cert1_price_8_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (priceCase 128 626 cost1 rate1 9 0) (fun _ => inferInstance) cert1_price_9_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))))))))))

private noncomputable def cert1_edge_0_0 : PLift (slice xs1 (edgeCase 42 113 0 4294967296 xs1 128 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_1_0 : PLift (slice xs1 (edgeCase 42 113 0 4294967296 xs1 128 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_2_0 : PLift (slice xs1 (edgeCase 42 113 0 4294967296 xs1 128 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_3_0 : PLift (slice xs1 (edgeCase 42 113 0 4294967296 xs1 128 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_4_0 : PLift (slice xs1 (edgeCase 42 113 0 4294967296 xs1 128 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_5_0 : PLift (slice xs1 (edgeCase 42 113 0 4294967296 xs1 128 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_6_0 : PLift (slice xs1 (edgeCase 42 113 0 4294967296 xs1 128 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert1_edge_7_0 : PLift (slice xs1 (edgeCase 42 113 0 4294967296 xs1 128 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem edge1 : ∀ k : Fin 8, ∀ j : Fin 1, ∀ U∈xs1.powerset, edgeCase 42 113 0 4294967296 xs1 128 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs1 (edgeCase 42 113 0 4294967296 xs1 128 0 0) (fun _ => inferInstance) cert1_edge_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (edgeCase 42 113 0 4294967296 xs1 128 1 0) (fun _ => inferInstance) cert1_edge_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (edgeCase 42 113 0 4294967296 xs1 128 2 0) (fun _ => inferInstance) cert1_edge_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (edgeCase 42 113 0 4294967296 xs1 128 3 0) (fun _ => inferInstance) cert1_edge_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (edgeCase 42 113 0 4294967296 xs1 128 4 0) (fun _ => inferInstance) cert1_edge_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (edgeCase 42 113 0 4294967296 xs1 128 5 0) (fun _ => inferInstance) cert1_edge_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (edgeCase 42 113 0 4294967296 xs1 128 6 0) (fun _ => inferInstance) cert1_edge_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs1 (edgeCase 42 113 0 4294967296 xs1 128 7 0) (fun _ => inferInstance) cert1_edge_7_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))))))))

private noncomputable def checkedAt369502 : PLift (requiredRow 42 113 0 4294967296 xs1) := ⟨by
  refine Or.inr ⟨128,626,13,cost1,rate1,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special1,
    price1,
    by decide +kernel,
    edge1⟩⟩

private abbrev xs2 : Finset ℕ := {31,43,47,103,113,127}
private abbrev cost2 : ℕ → ℚ := fun f => ((if f = 31 then 9 else if f = 47 then 11 else if f = 103 then 10 else 4) : ℚ) / 4096
private abbrev rate2 : ℚ := 4/4096

private noncomputable def cert2_special_0_0 : PLift (slice xs2 (specialCase 127 128 2140 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_special_0_1 : PLift (slice xs2 (specialCase 127 128 2140 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special2 : ∀ j : Fin 2, ∀ U∈xs2.powerset, specialCase 127 128 2140 j U :=
  (Fin.cases (ofSlice xs2 (specialCase 127 128 2140 0) (fun _ => inferInstance) cert2_special_0_0.down) (Fin.cases (ofSlice xs2 (specialCase 127 128 2140 1) (fun _ => inferInstance) cert2_special_0_1.down) (fun i => Fin.elim0 i)))

private noncomputable def cert2_price_0_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_1_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_2_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_3_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_4_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_5_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_6_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_7_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_8_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_9_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_10_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert2_price_11_0 : PLift (slice xs2 (priceCase 128 2140 cost2 rate2 11 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price2 : ∀ k : Fin 12, ∀ j : Fin 1, ∀ U∈xs2.powerset, priceCase 128 2140 cost2 rate2 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 0 0) (fun _ => inferInstance) cert2_price_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 1 0) (fun _ => inferInstance) cert2_price_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 2 0) (fun _ => inferInstance) cert2_price_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 3 0) (fun _ => inferInstance) cert2_price_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 4 0) (fun _ => inferInstance) cert2_price_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 5 0) (fun _ => inferInstance) cert2_price_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 6 0) (fun _ => inferInstance) cert2_price_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 7 0) (fun _ => inferInstance) cert2_price_7_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 8 0) (fun _ => inferInstance) cert2_price_8_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 9 0) (fun _ => inferInstance) cert2_price_9_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 10 0) (fun _ => inferInstance) cert2_price_10_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs2 (priceCase 128 2140 cost2 rate2 11 0) (fun _ => inferInstance) cert2_price_11_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))))))))))))

private noncomputable def checkedAt369503 : PLift (requiredRow 41 127 0 549755813888 xs2) := ⟨by
  refine Or.inr ⟨128,2140,13,cost2,rate2,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special2,
    price2,
    by decide +kernel,
    by intro k j U hU; dsimp only; intro hk hlo hhi hp hx; omega⟩⟩

private abbrev xs3 : Finset ℕ := {19,31,43,47,103,127}
private abbrev cost3 : ℕ → ℚ := fun f => ((if f = 19 then 217 else if f = 31 then 133 else if f = 47 then 175 else if f = 103 then 160 else 43) : ℚ) / 65536
private abbrev rate3 : ℚ := 470/65536

private noncomputable def cert3_special_0_0 : PLift (slice xs3 (specialCase 127 192 3119 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_special_0_1 : PLift (slice xs3 (specialCase 127 192 3119 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_special_0_2 : PLift (slice xs3 (specialCase 127 192 3119 2) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special3 : ∀ j : Fin 3, ∀ U∈xs3.powerset, specialCase 127 192 3119 j U :=
  (Fin.cases (ofSlice xs3 (specialCase 127 192 3119 0) (fun _ => inferInstance) cert3_special_0_0.down) (Fin.cases (ofSlice xs3 (specialCase 127 192 3119 1) (fun _ => inferInstance) cert3_special_0_1.down) (Fin.cases (ofSlice xs3 (specialCase 127 192 3119 2) (fun _ => inferInstance) cert3_special_0_2.down) (fun i => Fin.elim0 i))))

private noncomputable def cert3_price_0_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_0_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 0 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_1_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_1_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 1 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_2_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_2_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 2 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_3_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_3_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 3 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_4_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_4_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 4 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_5_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_5_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 5 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_6_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_6_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 6 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_7_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_7_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 7 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_8_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_8_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 8 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_9_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_9_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 9 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_10_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_10_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 10 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_11_0 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 11 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_price_11_1 : PLift (slice xs3 (priceCase 192 3119 cost3 rate3 11 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price3 : ∀ k : Fin 12, ∀ j : Fin 2, ∀ U∈xs3.powerset, priceCase 192 3119 cost3 rate3 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 0 0) (fun _ => inferInstance) cert3_price_0_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 0 1) (fun _ => inferInstance) cert3_price_0_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 1 0) (fun _ => inferInstance) cert3_price_1_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 1 1) (fun _ => inferInstance) cert3_price_1_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 2 0) (fun _ => inferInstance) cert3_price_2_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 2 1) (fun _ => inferInstance) cert3_price_2_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 3 0) (fun _ => inferInstance) cert3_price_3_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 3 1) (fun _ => inferInstance) cert3_price_3_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 4 0) (fun _ => inferInstance) cert3_price_4_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 4 1) (fun _ => inferInstance) cert3_price_4_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 5 0) (fun _ => inferInstance) cert3_price_5_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 5 1) (fun _ => inferInstance) cert3_price_5_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 6 0) (fun _ => inferInstance) cert3_price_6_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 6 1) (fun _ => inferInstance) cert3_price_6_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 7 0) (fun _ => inferInstance) cert3_price_7_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 7 1) (fun _ => inferInstance) cert3_price_7_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 8 0) (fun _ => inferInstance) cert3_price_8_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 8 1) (fun _ => inferInstance) cert3_price_8_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 9 0) (fun _ => inferInstance) cert3_price_9_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 9 1) (fun _ => inferInstance) cert3_price_9_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 10 0) (fun _ => inferInstance) cert3_price_10_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 10 1) (fun _ => inferInstance) cert3_price_10_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 11 0) (fun _ => inferInstance) cert3_price_11_0.down) (Fin.cases (ofSlice xs3 (priceCase 192 3119 cost3 rate3 11 1) (fun _ => inferInstance) cert3_price_11_1.down) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i)))))))))))))

private noncomputable def cert3_edge_0_0 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_0_1 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 0 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_1_0 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_1_1 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 1 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_2_0 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_2_1 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 2 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_3_0 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_3_1 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 3 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_4_0 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_4_1 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 4 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_5_0 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_5_1 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 5 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_6_0 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_6_1 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 6 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_7_0 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert3_edge_7_1 : PLift (slice xs3 (edgeCase 42 127 1 274877906944 xs3 192 7 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem edge3 : ∀ k : Fin 8, ∀ j : Fin 2, ∀ U∈xs3.powerset, edgeCase 42 127 1 274877906944 xs3 192 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 0 0) (fun _ => inferInstance) cert3_edge_0_0.down) (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 0 1) (fun _ => inferInstance) cert3_edge_0_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 1 0) (fun _ => inferInstance) cert3_edge_1_0.down) (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 1 1) (fun _ => inferInstance) cert3_edge_1_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 2 0) (fun _ => inferInstance) cert3_edge_2_0.down) (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 2 1) (fun _ => inferInstance) cert3_edge_2_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 3 0) (fun _ => inferInstance) cert3_edge_3_0.down) (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 3 1) (fun _ => inferInstance) cert3_edge_3_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 4 0) (fun _ => inferInstance) cert3_edge_4_0.down) (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 4 1) (fun _ => inferInstance) cert3_edge_4_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 5 0) (fun _ => inferInstance) cert3_edge_5_0.down) (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 5 1) (fun _ => inferInstance) cert3_edge_5_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 6 0) (fun _ => inferInstance) cert3_edge_6_0.down) (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 6 1) (fun _ => inferInstance) cert3_edge_6_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 7 0) (fun _ => inferInstance) cert3_edge_7_0.down) (Fin.cases (ofSlice xs3 (edgeCase 42 127 1 274877906944 xs3 192 7 1) (fun _ => inferInstance) cert3_edge_7_1.down) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i)))))))))

private noncomputable def checkedAt369504 : PLift (requiredRow 42 127 1 274877906944 xs3) := ⟨by
  refine Or.inr ⟨192,3119,13,cost3,rate3,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special3,
    price3,
    by decide +kernel,
    edge3⟩⟩

private abbrev xs4 : Finset ℕ := {31,43,47,103,127,151}
private abbrev cost4 : ℕ → ℚ := fun f => ((if f = 31 then 9 else if f = 47 then 11 else if f = 103 then 10 else if f = 127 then 6 else 5) : ℚ) / 4096
private abbrev rate4 : ℚ := 5/4096

private noncomputable def cert4_special_0_0 : PLift (slice xs4 (specialCase 151 384 1687 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_special_0_1 : PLift (slice xs4 (specialCase 151 384 1687 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_special_0_2 : PLift (slice xs4 (specialCase 151 384 1687 2) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special4 : ∀ j : Fin 3, ∀ U∈xs4.powerset, specialCase 151 384 1687 j U :=
  (Fin.cases (ofSlice xs4 (specialCase 151 384 1687 0) (fun _ => inferInstance) cert4_special_0_0.down) (Fin.cases (ofSlice xs4 (specialCase 151 384 1687 1) (fun _ => inferInstance) cert4_special_0_1.down) (Fin.cases (ofSlice xs4 (specialCase 151 384 1687 2) (fun _ => inferInstance) cert4_special_0_2.down) (fun i => Fin.elim0 i))))

private noncomputable def cert4_price_0_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_0_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 0 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_1_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_1_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 1 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_2_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_2_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 2 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_3_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_3_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 3 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_4_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_4_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 4 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_5_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_5_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 5 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_6_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_6_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 6 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_7_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_7_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 7 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_8_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_8_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 8 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_9_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_9_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 9 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_10_0 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_price_10_1 : PLift (slice xs4 (priceCase 384 1687 cost4 rate4 10 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price4 : ∀ k : Fin 11, ∀ j : Fin 2, ∀ U∈xs4.powerset, priceCase 384 1687 cost4 rate4 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 0 0) (fun _ => inferInstance) cert4_price_0_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 0 1) (fun _ => inferInstance) cert4_price_0_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 1 0) (fun _ => inferInstance) cert4_price_1_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 1 1) (fun _ => inferInstance) cert4_price_1_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 2 0) (fun _ => inferInstance) cert4_price_2_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 2 1) (fun _ => inferInstance) cert4_price_2_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 3 0) (fun _ => inferInstance) cert4_price_3_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 3 1) (fun _ => inferInstance) cert4_price_3_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 4 0) (fun _ => inferInstance) cert4_price_4_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 4 1) (fun _ => inferInstance) cert4_price_4_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 5 0) (fun _ => inferInstance) cert4_price_5_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 5 1) (fun _ => inferInstance) cert4_price_5_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 6 0) (fun _ => inferInstance) cert4_price_6_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 6 1) (fun _ => inferInstance) cert4_price_6_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 7 0) (fun _ => inferInstance) cert4_price_7_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 7 1) (fun _ => inferInstance) cert4_price_7_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 8 0) (fun _ => inferInstance) cert4_price_8_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 8 1) (fun _ => inferInstance) cert4_price_8_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 9 0) (fun _ => inferInstance) cert4_price_9_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 9 1) (fun _ => inferInstance) cert4_price_9_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 10 0) (fun _ => inferInstance) cert4_price_10_0.down) (Fin.cases (ofSlice xs4 (priceCase 384 1687 cost4 rate4 10 1) (fun _ => inferInstance) cert4_price_10_1.down) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))))))))))))

private noncomputable def cert4_edge_0_0 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_0_1 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 0 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_1_0 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_1_1 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 1 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_2_0 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_2_1 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 2 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_3_0 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_3_1 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 3 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_4_0 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_4_1 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 4 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_5_0 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_5_1 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 5 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_6_0 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_6_1 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 6 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_7_0 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_7_1 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 7 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_8_0 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert4_edge_8_1 : PLift (slice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 8 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem edge4 : ∀ k : Fin 9, ∀ j : Fin 2, ∀ U∈xs4.powerset, edgeCase 41 151 1 2199023255552 xs4 384 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 0 0) (fun _ => inferInstance) cert4_edge_0_0.down) (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 0 1) (fun _ => inferInstance) cert4_edge_0_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 1 0) (fun _ => inferInstance) cert4_edge_1_0.down) (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 1 1) (fun _ => inferInstance) cert4_edge_1_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 2 0) (fun _ => inferInstance) cert4_edge_2_0.down) (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 2 1) (fun _ => inferInstance) cert4_edge_2_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 3 0) (fun _ => inferInstance) cert4_edge_3_0.down) (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 3 1) (fun _ => inferInstance) cert4_edge_3_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 4 0) (fun _ => inferInstance) cert4_edge_4_0.down) (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 4 1) (fun _ => inferInstance) cert4_edge_4_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 5 0) (fun _ => inferInstance) cert4_edge_5_0.down) (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 5 1) (fun _ => inferInstance) cert4_edge_5_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 6 0) (fun _ => inferInstance) cert4_edge_6_0.down) (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 6 1) (fun _ => inferInstance) cert4_edge_6_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 7 0) (fun _ => inferInstance) cert4_edge_7_0.down) (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 7 1) (fun _ => inferInstance) cert4_edge_7_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 8 0) (fun _ => inferInstance) cert4_edge_8_0.down) (Fin.cases (ofSlice xs4 (edgeCase 41 151 1 2199023255552 xs4 384 8 1) (fun _ => inferInstance) cert4_edge_8_1.down) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))))))))))

private noncomputable def checkedAt369505 : PLift (requiredRow 41 151 1 2199023255552 xs4) := ⟨by
  refine Or.inr ⟨384,1687,13,cost4,rate4,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special4,
    price4,
    by decide +kernel,
    edge4⟩⟩

private abbrev xs5 : Finset ℕ := {31,43,47,103,127,151,191}
private abbrev cost5 : ℕ → ℚ := fun f => ((if f = 31 then 34 else if f = 103 then 40 else 9) : ℚ) / 16384
private abbrev rate5 : ℚ := 9/16384

private noncomputable def cert5_special_0_0 : PLift (slice xs5 (specialCase 191 752 3965 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_special_0_1 : PLift (slice xs5 (specialCase 191 752 3965 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special5 : ∀ j : Fin 2, ∀ U∈xs5.powerset, specialCase 191 752 3965 j U :=
  (Fin.cases (ofSlice xs5 (specialCase 191 752 3965 0) (fun _ => inferInstance) cert5_special_0_0.down) (Fin.cases (ofSlice xs5 (specialCase 191 752 3965 1) (fun _ => inferInstance) cert5_special_0_1.down) (fun i => Fin.elim0 i)))

private noncomputable def cert5_price_0_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_1_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_2_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_3_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_4_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_5_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_6_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_7_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_8_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_9_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_10_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_price_11_0 : PLift (slice xs5 (priceCase 752 3965 cost5 rate5 11 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price5 : ∀ k : Fin 12, ∀ j : Fin 1, ∀ U∈xs5.powerset, priceCase 752 3965 cost5 rate5 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 0 0) (fun _ => inferInstance) cert5_price_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 1 0) (fun _ => inferInstance) cert5_price_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 2 0) (fun _ => inferInstance) cert5_price_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 3 0) (fun _ => inferInstance) cert5_price_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 4 0) (fun _ => inferInstance) cert5_price_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 5 0) (fun _ => inferInstance) cert5_price_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 6 0) (fun _ => inferInstance) cert5_price_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 7 0) (fun _ => inferInstance) cert5_price_7_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 8 0) (fun _ => inferInstance) cert5_price_8_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 9 0) (fun _ => inferInstance) cert5_price_9_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 10 0) (fun _ => inferInstance) cert5_price_10_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (priceCase 752 3965 cost5 rate5 11 0) (fun _ => inferInstance) cert5_price_11_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))))))))))))

private noncomputable def cert5_edge_0_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_1_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_2_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_3_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_4_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_5_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_6_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_7_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_8_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert5_edge_9_0 : PLift (slice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem edge5 : ∀ k : Fin 10, ∀ j : Fin 1, ∀ U∈xs5.powerset, edgeCase 40 191 0 140737488355328 xs5 752 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 0 0) (fun _ => inferInstance) cert5_edge_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 1 0) (fun _ => inferInstance) cert5_edge_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 2 0) (fun _ => inferInstance) cert5_edge_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 3 0) (fun _ => inferInstance) cert5_edge_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 4 0) (fun _ => inferInstance) cert5_edge_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 5 0) (fun _ => inferInstance) cert5_edge_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 6 0) (fun _ => inferInstance) cert5_edge_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 7 0) (fun _ => inferInstance) cert5_edge_7_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 8 0) (fun _ => inferInstance) cert5_edge_8_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs5 (edgeCase 40 191 0 140737488355328 xs5 752 9 0) (fun _ => inferInstance) cert5_edge_9_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))))))))))

private noncomputable def checkedAt369506 : PLift (requiredRow 40 191 0 140737488355328 xs5) := ⟨by
  refine Or.inr ⟨752,3965,13,cost5,rate5,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special5,
    price5,
    by decide +kernel,
    edge5⟩⟩

private abbrev xs6 : Finset ℕ := {31,43,103,127,151,191,751}
private abbrev cost6 : ℕ → ℚ := fun f => ((if f = 31 then 133 else if f = 43 then 24 else if f = 103 then 160 else if f = 151 then 28 else if f = 751 then 22 else 12) : ℚ) / 65536
private abbrev rate6 : ℚ := 12/65536

private noncomputable def cert6_special_0_0 : PLift (slice xs6 (specialCase 751 752 11093 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_special_0_1 : PLift (slice xs6 (specialCase 751 752 11093 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special6 : ∀ j : Fin 2, ∀ U∈xs6.powerset, specialCase 751 752 11093 j U :=
  (Fin.cases (ofSlice xs6 (specialCase 751 752 11093 0) (fun _ => inferInstance) cert6_special_0_0.down) (Fin.cases (ofSlice xs6 (specialCase 751 752 11093 1) (fun _ => inferInstance) cert6_special_0_1.down) (fun i => Fin.elim0 i)))

private noncomputable def cert6_price_0_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_1_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_2_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_3_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_4_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_5_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_6_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_7_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_8_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_9_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_10_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_11_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 11 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_12_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 12 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert6_price_13_0 : PLift (slice xs6 (priceCase 752 11093 cost6 rate6 13 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price6 : ∀ k : Fin 14, ∀ j : Fin 1, ∀ U∈xs6.powerset, priceCase 752 11093 cost6 rate6 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 0 0) (fun _ => inferInstance) cert6_price_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 1 0) (fun _ => inferInstance) cert6_price_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 2 0) (fun _ => inferInstance) cert6_price_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 3 0) (fun _ => inferInstance) cert6_price_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 4 0) (fun _ => inferInstance) cert6_price_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 5 0) (fun _ => inferInstance) cert6_price_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 6 0) (fun _ => inferInstance) cert6_price_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 7 0) (fun _ => inferInstance) cert6_price_7_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 8 0) (fun _ => inferInstance) cert6_price_8_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 9 0) (fun _ => inferInstance) cert6_price_9_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 10 0) (fun _ => inferInstance) cert6_price_10_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 11 0) (fun _ => inferInstance) cert6_price_11_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 12 0) (fun _ => inferInstance) cert6_price_12_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs6 (priceCase 752 11093 cost6 rate6 13 0) (fun _ => inferInstance) cert6_price_13_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))))))))))))))

private noncomputable def checkedAt369507 : PLift (requiredRow 39 751 0 2251799813685248 xs6) := ⟨by
  refine Or.inr ⟨752,11093,13,cost6,rate6,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special6,
    price6,
    by decide +kernel,
    by intro k j U hU; dsimp only; intro hk hlo hhi hp hx; omega⟩⟩

private abbrev xs7 : Finset ℕ := {31,47,103,127,151,257}
private abbrev cost7 : ℕ → ℚ := fun f => ((if f = 31 then 67 else if f = 47 then 88 else if f = 103 then 80 else if f = 257 then 16 else 15) : ℚ) / 32768
private abbrev rate7 : ℚ := 15/32768

private noncomputable def cert7_special_0_0 : PLift (slice xs7 (specialCase 257 258 4506 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_special_0_1 : PLift (slice xs7 (specialCase 257 258 4506 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special7 : ∀ j : Fin 2, ∀ U∈xs7.powerset, specialCase 257 258 4506 j U :=
  (Fin.cases (ofSlice xs7 (specialCase 257 258 4506 0) (fun _ => inferInstance) cert7_special_0_0.down) (Fin.cases (ofSlice xs7 (specialCase 257 258 4506 1) (fun _ => inferInstance) cert7_special_0_1.down) (fun i => Fin.elim0 i)))

private noncomputable def cert7_price_0_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_1_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_2_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_3_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_4_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_5_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_6_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_7_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_8_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_9_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_10_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_11_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 11 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert7_price_12_0 : PLift (slice xs7 (priceCase 258 4506 cost7 rate7 12 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price7 : ∀ k : Fin 13, ∀ j : Fin 1, ∀ U∈xs7.powerset, priceCase 258 4506 cost7 rate7 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 0 0) (fun _ => inferInstance) cert7_price_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 1 0) (fun _ => inferInstance) cert7_price_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 2 0) (fun _ => inferInstance) cert7_price_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 3 0) (fun _ => inferInstance) cert7_price_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 4 0) (fun _ => inferInstance) cert7_price_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 5 0) (fun _ => inferInstance) cert7_price_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 6 0) (fun _ => inferInstance) cert7_price_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 7 0) (fun _ => inferInstance) cert7_price_7_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 8 0) (fun _ => inferInstance) cert7_price_8_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 9 0) (fun _ => inferInstance) cert7_price_9_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 10 0) (fun _ => inferInstance) cert7_price_10_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 11 0) (fun _ => inferInstance) cert7_price_11_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs7 (priceCase 258 4506 cost7 rate7 12 0) (fun _ => inferInstance) cert7_price_12_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i))))))))))))))

private noncomputable def checkedAt369508 : PLift (requiredRow 40 257 0 4398046511104 xs7) := ⟨by
  refine Or.inr ⟨258,4506,13,cost7,rate7,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special7,
    price7,
    by decide +kernel,
    by intro k j U hU; dsimp only; intro hk hlo hhi hp hx; omega⟩⟩

private abbrev xs8 : Finset ℕ := {31,43,103,127,151,281}
private abbrev cost8 : ℕ → ℚ := fun f => ((if f = 31 then 17 else if f = 103 then 20 else if f = 281 then 15 else 7) : ℚ) / 8192
private abbrev rate8 : ℚ := 7/8192

private noncomputable def cert8_special_0_0 : PLift (slice xs8 (specialCase 281 282 2491 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_special_0_1 : PLift (slice xs8 (specialCase 281 282 2491 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special8 : ∀ j : Fin 2, ∀ U∈xs8.powerset, specialCase 281 282 2491 j U :=
  (Fin.cases (ofSlice xs8 (specialCase 281 282 2491 0) (fun _ => inferInstance) cert8_special_0_0.down) (Fin.cases (ofSlice xs8 (specialCase 281 282 2491 1) (fun _ => inferInstance) cert8_special_0_1.down) (fun i => Fin.elim0 i)))

private noncomputable def cert8_price_0_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_1_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_2_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_3_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_4_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_5_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_6_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_7_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_8_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_9_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_10_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert8_price_11_0 : PLift (slice xs8 (priceCase 282 2491 cost8 rate8 11 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price8 : ∀ k : Fin 12, ∀ j : Fin 1, ∀ U∈xs8.powerset, priceCase 282 2491 cost8 rate8 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 0 0) (fun _ => inferInstance) cert8_price_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 1 0) (fun _ => inferInstance) cert8_price_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 2 0) (fun _ => inferInstance) cert8_price_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 3 0) (fun _ => inferInstance) cert8_price_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 4 0) (fun _ => inferInstance) cert8_price_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 5 0) (fun _ => inferInstance) cert8_price_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 6 0) (fun _ => inferInstance) cert8_price_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 7 0) (fun _ => inferInstance) cert8_price_7_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 8 0) (fun _ => inferInstance) cert8_price_8_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 9 0) (fun _ => inferInstance) cert8_price_9_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 10 0) (fun _ => inferInstance) cert8_price_10_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs8 (priceCase 282 2491 cost8 rate8 11 0) (fun _ => inferInstance) cert8_price_11_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)))))))))))))

private noncomputable def checkedAt369509 : PLift (requiredRow 40 281 0 4398046511104 xs8) := ⟨by
  refine Or.inr ⟨282,2491,13,cost8,rate8,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special8,
    price8,
    by decide +kernel,
    by intro k j U hU; dsimp only; intro hk hlo hhi hp hx; omega⟩⟩

private abbrev xs9 : Finset ℕ := {31,43,47,103,127,151,383}
private abbrev cost9 : ℕ → ℚ := fun f => ((if f = 31 then 67 else if f = 47 then 88 else if f = 103 then 80 else if f = 383 then 43 else 15) : ℚ) / 32768
private abbrev rate9 : ℚ := 15/32768

private noncomputable def cert9_special_0_0 : PLift (slice xs9 (specialCase 383 384 4640 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_special_0_1 : PLift (slice xs9 (specialCase 383 384 4640 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special9 : ∀ j : Fin 2, ∀ U∈xs9.powerset, specialCase 383 384 4640 j U :=
  (Fin.cases (ofSlice xs9 (specialCase 383 384 4640 0) (fun _ => inferInstance) cert9_special_0_0.down) (Fin.cases (ofSlice xs9 (specialCase 383 384 4640 1) (fun _ => inferInstance) cert9_special_0_1.down) (fun i => Fin.elim0 i)))

private noncomputable def cert9_price_0_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_1_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_2_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_3_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_4_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_5_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_6_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_7_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_8_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_9_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_10_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_11_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 11 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert9_price_12_0 : PLift (slice xs9 (priceCase 384 4640 cost9 rate9 12 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price9 : ∀ k : Fin 13, ∀ j : Fin 1, ∀ U∈xs9.powerset, priceCase 384 4640 cost9 rate9 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 0 0) (fun _ => inferInstance) cert9_price_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 1 0) (fun _ => inferInstance) cert9_price_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 2 0) (fun _ => inferInstance) cert9_price_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 3 0) (fun _ => inferInstance) cert9_price_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 4 0) (fun _ => inferInstance) cert9_price_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 5 0) (fun _ => inferInstance) cert9_price_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 6 0) (fun _ => inferInstance) cert9_price_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 7 0) (fun _ => inferInstance) cert9_price_7_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 8 0) (fun _ => inferInstance) cert9_price_8_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 9 0) (fun _ => inferInstance) cert9_price_9_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 10 0) (fun _ => inferInstance) cert9_price_10_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 11 0) (fun _ => inferInstance) cert9_price_11_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs9 (priceCase 384 4640 cost9 rate9 12 0) (fun _ => inferInstance) cert9_price_12_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i))))))))))))))

private noncomputable def checkedAt369510 : PLift (requiredRow 40 383 0 281474976710656 xs9) := ⟨by
  refine Or.inr ⟨384,4640,13,cost9,rate9,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special9,
    price9,
    by decide +kernel,
    by intro k j U hU; dsimp only; intro hk hlo hhi hp hx; omega⟩⟩

private abbrev xs10 : Finset ℕ := {19,31,43,47,103,127,191}
private abbrev cost10 : ℕ → ℚ := fun f => ((if f = 19 then 55 else if f = 31 then 34 else if f = 47 then 44 else if f = 103 then 40 else 17) : ℚ) / 16384
private abbrev rate10 : ℚ := 17/16384

private noncomputable def cert10_special_0_0 : PLift (slice xs10 (specialCase 191 192 1986 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_special_0_1 : PLift (slice xs10 (specialCase 191 192 1986 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special10 : ∀ j : Fin 2, ∀ U∈xs10.powerset, specialCase 191 192 1986 j U :=
  (Fin.cases (ofSlice xs10 (specialCase 191 192 1986 0) (fun _ => inferInstance) cert10_special_0_0.down) (Fin.cases (ofSlice xs10 (specialCase 191 192 1986 1) (fun _ => inferInstance) cert10_special_0_1.down) (fun i => Fin.elim0 i)))

private noncomputable def cert10_price_0_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_1_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_2_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_3_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_4_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_5_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_6_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_7_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_8_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_9_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert10_price_10_0 : PLift (slice xs10 (priceCase 192 1986 cost10 rate10 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price10 : ∀ k : Fin 11, ∀ j : Fin 1, ∀ U∈xs10.powerset, priceCase 192 1986 cost10 rate10 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 0 0) (fun _ => inferInstance) cert10_price_0_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 1 0) (fun _ => inferInstance) cert10_price_1_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 2 0) (fun _ => inferInstance) cert10_price_2_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 3 0) (fun _ => inferInstance) cert10_price_3_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 4 0) (fun _ => inferInstance) cert10_price_4_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 5 0) (fun _ => inferInstance) cert10_price_5_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 6 0) (fun _ => inferInstance) cert10_price_6_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 7 0) (fun _ => inferInstance) cert10_price_7_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 8 0) (fun _ => inferInstance) cert10_price_8_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 9 0) (fun _ => inferInstance) cert10_price_9_0.down) (fun i => Fin.elim0 i)) (Fin.cases (Fin.cases (ofSlice xs10 (priceCase 192 1986 cost10 rate10 10 0) (fun _ => inferInstance) cert10_price_10_0.down) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i))))))))))))

private noncomputable def checkedAt369511 : PLift (requiredRow 41 191 0 17592186044416 xs10) := ⟨by
  refine Or.inr ⟨192,1986,13,cost10,rate10,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special10,
    price10,
    by decide +kernel,
    by intro k j U hU; dsimp only; intro hk hlo hhi hp hx; omega⟩⟩

private abbrev xs11 : Finset ℕ := {31,43,47,103,151}
private abbrev cost11 : ℕ → ℚ := fun f => ((if f = 31 then 34 else if f = 47 then 44 else if f = 103 then 40 else 19) : ℚ) / 16384
private abbrev rate11 : ℚ := 173/16384

private noncomputable def cert11_special_0_0 : PLift (slice xs11 (specialCase 151 152 1783 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_special_0_1 : PLift (slice xs11 (specialCase 151 152 1783 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_special_0_2 : PLift (slice xs11 (specialCase 151 152 1783 2) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem special11 : ∀ j : Fin 3, ∀ U∈xs11.powerset, specialCase 151 152 1783 j U :=
  (Fin.cases (ofSlice xs11 (specialCase 151 152 1783 0) (fun _ => inferInstance) cert11_special_0_0.down) (Fin.cases (ofSlice xs11 (specialCase 151 152 1783 1) (fun _ => inferInstance) cert11_special_0_1.down) (Fin.cases (ofSlice xs11 (specialCase 151 152 1783 2) (fun _ => inferInstance) cert11_special_0_2.down) (fun i => Fin.elim0 i))))

private noncomputable def cert11_price_0_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 0 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_0_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 0 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_1_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 1 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_1_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 1 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_2_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 2 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_2_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 2 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_3_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 3 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_3_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 3 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_4_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 4 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_4_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 4 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_5_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 5 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_5_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 5 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_6_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 6 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_6_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 6 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_7_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 7 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_7_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 7 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_8_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 8 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_8_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 8 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_9_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 9 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_9_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 9 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_10_0 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 10 0) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private noncomputable def cert11_price_10_1 : PLift (slice xs11 (priceCase 152 1783 cost11 rate11 10 1) (fun _ => inferInstance)) := ⟨by decide +kernel⟩

private theorem price11 : ∀ k : Fin 11, ∀ j : Fin 2, ∀ U∈xs11.powerset, priceCase 152 1783 cost11 rate11 k j U :=
  (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 0 0) (fun _ => inferInstance) cert11_price_0_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 0 1) (fun _ => inferInstance) cert11_price_0_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 1 0) (fun _ => inferInstance) cert11_price_1_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 1 1) (fun _ => inferInstance) cert11_price_1_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 2 0) (fun _ => inferInstance) cert11_price_2_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 2 1) (fun _ => inferInstance) cert11_price_2_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 3 0) (fun _ => inferInstance) cert11_price_3_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 3 1) (fun _ => inferInstance) cert11_price_3_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 4 0) (fun _ => inferInstance) cert11_price_4_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 4 1) (fun _ => inferInstance) cert11_price_4_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 5 0) (fun _ => inferInstance) cert11_price_5_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 5 1) (fun _ => inferInstance) cert11_price_5_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 6 0) (fun _ => inferInstance) cert11_price_6_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 6 1) (fun _ => inferInstance) cert11_price_6_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 7 0) (fun _ => inferInstance) cert11_price_7_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 7 1) (fun _ => inferInstance) cert11_price_7_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 8 0) (fun _ => inferInstance) cert11_price_8_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 8 1) (fun _ => inferInstance) cert11_price_8_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 9 0) (fun _ => inferInstance) cert11_price_9_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 9 1) (fun _ => inferInstance) cert11_price_9_1.down) (fun i => Fin.elim0 i))) (Fin.cases (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 10 0) (fun _ => inferInstance) cert11_price_10_0.down) (Fin.cases (ofSlice xs11 (priceCase 152 1783 cost11 rate11 10 1) (fun _ => inferInstance) cert11_price_10_1.down) (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))))))))))))

private noncomputable def checkedAt369512 : PLift (requiredRow 42 151 1 17179869184 xs11) := ⟨by
  refine Or.inr ⟨152,1783,13,cost11,rate11,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    special11,
    price11,
    by decide +kernel,
    by intro k j U hU; dsimp only; intro hk hlo hhi hp hx; omega⟩⟩

theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [family] at h
  · intro l b c D X h
    dsimp only [family] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 43 := by omega
      exact checkedAt369501.down
    · obtain rfl : l = 42 := by omega
      exact checkedAt369502.down
    · obtain rfl : l = 41 := by omega
      exact checkedAt369503.down
    · obtain rfl : l = 42 := by omega
      exact checkedAt369504.down
    · obtain rfl : l = 41 := by omega
      exact checkedAt369505.down
    · obtain rfl : l = 40 := by omega
      exact checkedAt369506.down
    · obtain rfl : l = 39 := by omega
      exact checkedAt369507.down
    · obtain rfl : l = 40 := by omega
      exact checkedAt369508.down
    · obtain rfl : l = 40 := by omega
      exact checkedAt369509.down
    · obtain rfl : l = 40 := by omega
      exact checkedAt369510.down
    · obtain rfl : l = 41 := by omega
      exact checkedAt369511.down
    · obtain rfl : l = 42 := by omega
      exact checkedAt369512.down

end MathFleet.W406.CompactTail103

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  MathFleet.W406.CompactTail103.witness
