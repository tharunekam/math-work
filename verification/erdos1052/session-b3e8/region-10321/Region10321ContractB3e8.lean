import H3Region10321B3e8

/-!
# Exact canonical contract for the w = 10321 regional leaf

This independent guard is derived from the immutable original canonical H3
statement. It retains every arithmetic premise and the complete conclusion,
adds only the explicit regional restriction, and has no row-closure premise.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace E1052SessionB3e8.Region10321Guard

theorem exact_registered_contract :
    ∀ n w z s : ℕ, w = 10321 → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361) :=
  @E1052SessionB3e8.Region10321.registered

end E1052SessionB3e8.Region10321Guard

#print axioms E1052SessionB3e8.Region10321Guard.exact_registered_contract
