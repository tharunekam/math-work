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

def HasWitness (level lower remainingThree scale : ℕ) (primes : Finset ℕ) : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W level lower remainingThree scale primes ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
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
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

private theorem shift {l b c D : ℕ} {X : Finset ℕ} (d : ℕ)
    (witness : HasWitness l b c D X) : HasWitness (l+d) b c D X := by
  rcases witness with ⟨W,root,empty,step⟩
  let family := fun n b c D X => ∃ i : ℕ, n = i+d ∧ W i b c D X
  refine ⟨family, ⟨l,rfl,root⟩, ?_, ?_⟩
  · rintro b c D X ⟨i,h,wi⟩
    obtain rfl : i = 0 := by omega
    exact empty b c D X wi
  · rintro n b c D X ⟨i,h,wi⟩
    cases i with
    | zero => exact (empty b c D X wi).elim
    | succ i =>
      have hn : n = i+d := by omega
      subst n
      rcases step i b c D X wi with term | ⟨z,H,e,cost,rate,h1,h2,h3,h4,h5,h6,h7,h8,h9,edges⟩
      · exact Or.inl term
      · refine Or.inr ⟨z,H,e,cost,rate,h1,h2,h3,h4,h5,h6,h7,h8,h9,?_⟩
        intro k j U hU
        dsimp only
        intro hk hb hz hp out
        exact ⟨i,rfl,edges k j U hU hk hb hz hp out⟩

private theorem fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
    (P : Fin m → Fin n → Finset ℕ → Prop)
    (d : ∀ k j U, Decidable (P k j U))
    (empty : ((((Finset.univ : Finset (Fin m)).product
      (Finset.univ : Finset (Fin n))).product S).filter
        (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
    ∀ k j U, U ∈ S → P k j U := by
  intro k j U member
  letI : Decidable (P k j U) := d k j U
  by_cases good : P k j U
  · exact good
  · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
    have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
        (Finset.univ : Finset (Fin n))).product S).filter
          (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
    exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)

private abbrev family (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l = 5 ∧ b = 103 ∧ c = 1 ∧ D = 2147483648 ∧ X = {19,31,43,47,103}) ∨
  (l = 4 ∧ b = 113 ∧ c = 0 ∧ D = 4294967296 ∧ X = {31,43,47,103,113}) ∨
  (l = 3 ∧ b = 127 ∧ c = 0 ∧ D = 549755813888 ∧ X = {31,43,47,103,113,127}) ∨
  (l = 4 ∧ b = 127 ∧ c = 1 ∧ D = 274877906944 ∧ X = {19,31,43,47,103,127}) ∨
  (l = 3 ∧ b = 151 ∧ c = 1 ∧ D = 2199023255552 ∧ X = {31,43,47,103,127,151}) ∨
  (l = 2 ∧ b = 191 ∧ c = 0 ∧ D = 140737488355328 ∧ X = {31,43,47,103,127,151,191}) ∨
  (l = 1 ∧ b = 751 ∧ c = 0 ∧ D = 2251799813685248 ∧ X = {31,43,103,127,151,191,751}) ∨
  (l = 2 ∧ b = 257 ∧ c = 0 ∧ D = 4398046511104 ∧ X = {31,47,103,127,151,257}) ∨
  (l = 2 ∧ b = 281 ∧ c = 0 ∧ D = 4398046511104 ∧ X = {31,43,103,127,151,281}) ∨
  (l = 2 ∧ b = 383 ∧ c = 0 ∧ D = 281474976710656 ∧ X = {31,43,47,103,127,151,383}) ∨
  (l = 3 ∧ b = 191 ∧ c = 0 ∧ D = 17592186044416 ∧ X = {19,31,43,47,103,127,191}) ∨
  (l = 4 ∧ b = 151 ∧ c = 1 ∧ D = 17179869184 ∧ X = {31,43,47,103,151})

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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369501 :
    PLift (requiredRow 4 103 1 2147483648 {19,31,43,47,103}) := ⟨by
  refine Or.inr ⟨152, 705, 13,
    (fun f => ((if f = 19 then 4 else 3) : ℚ) / 1024), (11/1024 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine fromFinite _ _ (fun k j U => ?_) ?_
  · infer_instance
  · decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369502 :
    PLift (requiredRow 3 113 0 4294967296 {31,43,47,103,113}) := ⟨by
  refine Or.inr ⟨128, 626, 13,
    (fun _ => (7/2048 : ℚ)), (7/2048 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine fromFinite _ _ (fun k j U => ?_) ?_
  · infer_instance
  · decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369503 :
    PLift (requiredRow 2 127 0 549755813888 {31,43,47,103,113,127}) := ⟨by
  refine Or.inr ⟨128, 2140, 13,
    (fun f => ((if f = 31 then 9 else if f = 47 then 11 else if f = 103 then 10 else 4) : ℚ) / 4096), (4/4096 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369504 :
    PLift (requiredRow 3 127 1 274877906944 {19,31,43,47,103,127}) := ⟨by
  refine Or.inr ⟨192, 3119, 13,
    (fun f => ((if f = 19 then 217 else if f = 31 then 133 else if f = 47 then 175 else if f = 103 then 160 else 43) : ℚ) / 65536), (470/65536 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine fromFinite _ _ (fun k j U => ?_) ?_
  · infer_instance
  · decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369505 :
    PLift (requiredRow 2 151 1 2199023255552 {31,43,47,103,127,151}) := ⟨by
  refine Or.inr ⟨384, 1687, 13,
    (fun f => ((if f = 31 then 9 else if f = 47 then 11 else if f = 103 then 10 else if f = 127 then 6 else 5) : ℚ) / 4096), (5/4096 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine fromFinite _ _ (fun k j U => ?_) ?_
  · infer_instance
  · decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369506 :
    PLift (requiredRow 1 191 0 140737488355328 {31,43,47,103,127,151,191}) := ⟨by
  refine Or.inr ⟨752, 3965, 13,
    (fun f => ((if f = 31 then 34 else if f = 103 then 40 else 9) : ℚ) / 16384), (9/16384 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine fromFinite _ _ (fun k j U => ?_) ?_
  · infer_instance
  · decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369507 :
    PLift (requiredRow 0 751 0 2251799813685248 {31,43,103,127,151,191,751}) := ⟨by
  refine Or.inr ⟨752, 11093, 13,
    (fun f => ((if f = 31 then 133 else if f = 43 then 24 else if f = 103 then 160 else if f = 151 then 28 else if f = 751 then 22 else 12) : ℚ) / 65536), (12/65536 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369508 :
    PLift (requiredRow 1 257 0 4398046511104 {31,47,103,127,151,257}) := ⟨by
  refine Or.inr ⟨258, 4506, 13,
    (fun f => ((if f = 31 then 67 else if f = 47 then 88 else if f = 103 then 80 else if f = 257 then 16 else 15) : ℚ) / 32768), (15/32768 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369509 :
    PLift (requiredRow 1 281 0 4398046511104 {31,43,103,127,151,281}) := ⟨by
  refine Or.inr ⟨282, 2491, 13,
    (fun f => ((if f = 31 then 17 else if f = 103 then 20 else if f = 281 then 15 else 7) : ℚ) / 8192), (7/8192 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369510 :
    PLift (requiredRow 1 383 0 281474976710656 {31,43,47,103,127,151,383}) := ⟨by
  refine Or.inr ⟨384, 4640, 13,
    (fun f => ((if f = 31 then 67 else if f = 47 then 88 else if f = 103 then 80 else if f = 383 then 43 else 15) : ℚ) / 32768), (15/32768 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369511 :
    PLift (requiredRow 2 191 0 17592186044416 {19,31,43,47,103,127,191}) := ⟨by
  refine Or.inr ⟨192, 1986, 13,
    (fun f => ((if f = 19 then 55 else if f = 31 then 34 else if f = 47 then 44 else if f = 103 then 40 else 17) : ℚ) / 16384), (17/16384 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedAt369512 :
    PLift (requiredRow 3 151 1 17179869184 {31,43,47,103,151}) := ⟨by
  refine Or.inr ⟨152, 1783, 13,
    (fun f => ((if f = 31 then 34 else if f = 47 then 44 else if f = 103 then 40 else 19) : ℚ) / 16384), (173/16384 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hlo hhi hp hx
  omega⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem fiveLevels : HasWitness 5 103 1 2147483648 {19,31,43,47,103} := by
  refine ⟨family, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [family] at h
  · intro l b c D X h
    dsimp only [family] at h
    rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩ | ⟨hl,rfl,rfl,rfl,rfl⟩
    · obtain rfl : l = 4 := by omega
      exact checkedAt369501.down
    · obtain rfl : l = 3 := by omega
      exact checkedAt369502.down
    · obtain rfl : l = 2 := by omega
      exact checkedAt369503.down
    · obtain rfl : l = 3 := by omega
      exact checkedAt369504.down
    · obtain rfl : l = 2 := by omega
      exact checkedAt369505.down
    · obtain rfl : l = 1 := by omega
      exact checkedAt369506.down
    · obtain rfl : l = 0 := by omega
      exact checkedAt369507.down
    · obtain rfl : l = 1 := by omega
      exact checkedAt369508.down
    · obtain rfl : l = 1 := by omega
      exact checkedAt369509.down
    · obtain rfl : l = 1 := by omega
      exact checkedAt369510.down
    · obtain rfl : l = 2 := by omega
      exact checkedAt369511.down
    · obtain rfl : l = 3 := by omega
      exact checkedAt369512.down

theorem witness : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  shift 39 fiveLevels

end MathFleet.W406.CompactTail103

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  MathFleet.W406.CompactTail103.witness
