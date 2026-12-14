import RegionBridgeB3e8

/-!
# Independent canonical type contracts for the regional Erdős 1052 bridge

Session sess-20261214-0606-b3e8. This verification module expands every regional
premise and transcribes the original canonical H3 body from its pinned source.
It supplies no concrete row closures or complete H3 proof.
-/

set_option autoImplicit false

namespace E1052SessionB3e8.RegionBridgeTypeGuard

theorem original_H3_definition :
    _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3 =
    (∀ n w z s : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361)) := rfl

theorem regional_search_definition (region : Nat → Prop) :
    _root_.E1052SessionB3e8.RegionBridge.RejectedSearchesIn region =
    (∀ w : Nat, region w → 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
      _root_.WitegMaskTables.kept w = false →
      ∃ e : Nat, e ≤ 53 ∧
        ((_root_.WitegForest.searchMode w e .ordinary).unresolved = 0 ∨
         (_root_.WitegForest.searchMode w e .sixHoles).unresolved = 0)) := rfl

theorem pointwise_cover_contract :
    ∀ w : Nat, 2626 ≤ w → w % 4 = 1 →
      _root_.WitegMaskTables.kept w = false →
      (w ∈ _root_.WitegRejectedCover.ordinaryRows →
        (_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0) →
      (w ∈ _root_.WitegRejectedCover.sixHoleRows →
        (_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0) →
      ∃ e : Nat, e ≤ 53 ∧
        ((_root_.WitegForest.searchMode w e .ordinary).unresolved = 0 ∨
         (_root_.WitegForest.searchMode w e .sixHoles).unresolved = 0) :=
  @_root_.E1052SessionB3e8.RegionBridge.rejected_search_at_of_local_rows

theorem regional_search_contract :
    ∀ region : Nat → Prop,
    (∀ w : Nat, region w → w ∈ _root_.WitegRejectedCover.ordinaryRows →
      (_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0) →
    (∀ w : Nat, region w → w ∈ _root_.WitegRejectedCover.sixHoleRows →
      (_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0) →
    (∀ w : Nat, region w → 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
      _root_.WitegMaskTables.kept w = false →
      ∃ e : Nat, e ≤ 53 ∧
        ((_root_.WitegForest.searchMode w e .ordinary).unresolved = 0 ∨
         (_root_.WitegForest.searchMode w e .sixHoles).unresolved = 0)) :=
  @_root_.E1052SessionB3e8.RegionBridge.rejected_searches_in_of_local_rows

theorem registered_from_rejected_contract :
    ∀ region : Nat → Prop,
    (∀ w : Nat, region w → 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
      _root_.WitegMaskTables.kept w = false →
      ∃ e : Nat, e ≤ 53 ∧
        ((_root_.WitegForest.searchMode w e .ordinary).unresolved = 0 ∨
         (_root_.WitegForest.searchMode w e .sixHoles).unresolved = 0)) →
    ∀ n w z s : ℕ, region w → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361) :=
  @_root_.E1052SessionB3e8.RegionBridge.registered_in_of_rejected_searches

theorem registered_from_rows_contract :
    ∀ region : Nat → Prop,
    (∀ w : Nat, region w → w ∈ _root_.WitegRejectedCover.ordinaryRows →
      (_root_.WitegForest.searchMode w 53 .ordinary).unresolved = 0) →
    (∀ w : Nat, region w → w ∈ _root_.WitegRejectedCover.sixHoleRows →
      (_root_.WitegForest.searchMode w 53 .sixHoles).unresolved = 0) →
    ∀ n w z s : ℕ, region w → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361) :=
  @_root_.E1052SessionB3e8.RegionBridge.registered_in_of_local_rows

end E1052SessionB3e8.RegionBridgeTypeGuard

#print axioms E1052SessionB3e8.RegionBridge.RejectedSearchesIn
#print axioms E1052SessionB3e8.RegionBridge.rejected_search_at_of_local_rows
#print axioms E1052SessionB3e8.RegionBridge.rejected_searches_in_of_local_rows
#print axioms E1052SessionB3e8.RegionBridge.registered_in_of_rejected_searches
#print axioms E1052SessionB3e8.RegionBridge.registered_in_of_local_rows
#print axioms E1052SessionB3e8.RegionBridgeTypeGuard.original_H3_definition
#print axioms E1052SessionB3e8.RegionBridgeTypeGuard.regional_search_definition
#print axioms E1052SessionB3e8.RegionBridgeTypeGuard.pointwise_cover_contract
#print axioms E1052SessionB3e8.RegionBridgeTypeGuard.regional_search_contract
#print axioms E1052SessionB3e8.RegionBridgeTypeGuard.registered_from_rejected_contract
#print axioms E1052SessionB3e8.RegionBridgeTypeGuard.registered_from_rows_contract
