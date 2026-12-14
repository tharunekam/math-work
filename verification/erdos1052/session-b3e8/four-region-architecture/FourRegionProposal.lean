import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1

/-!
# Draft exhaustive mathematical regions for the registered H3 assertion

Source-only architecture proposal by sess-20261214-0606-b3e8.
R1 is an unreserved illustrative slot. No canonical reduction or PR is created.
Every child retains the complete original arithmetic hypotheses and conclusion.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H3_R1

def H1 : Prop := ∀ n w z s : ℕ, (w ≤ 6997) → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361)

def H2 : Prop := ∀ n w z s : ℕ, (6997 < w ∧ w ≤ 11689) → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361)

def H3 : Prop := ∀ n w z s : ℕ, (11689 < w ∧ w ≤ 19157) → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361)

def H4 : Prop := ∀ n w z s : ℕ, (19157 < w) → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n w z s inputs lo large residue binary multiple height divisor
  by_cases a : w ≤ 6997
  · exact h1 n w z s a inputs lo large residue binary multiple height divisor
  · by_cases b : w ≤ 11689
    · exact h2 n w z s ⟨by omega, b⟩ inputs lo large residue binary multiple height divisor
    · by_cases c : w ≤ 19157
      · exact h3 n w z s ⟨by omega, c⟩ inputs lo large residue binary multiple height divisor
      · exact h4 n w z s (by omega) inputs lo large residue binary multiple height divisor

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H3_R1
