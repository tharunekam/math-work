import H3ConditionalSuffixB3e8

/-!
# Regional bridge for the exact registered Erdős 1052 H3 assertion

Session sess-20261214-0606-b3e8. Research module only.
The imported prefix retains the original Witeg, ced9, d425, 324f and f2f3 credits.
This file generalizes the already checked registered bridge by supplying only
closures for the current value of w in a specified region. Every original
mathematical premise and every component of the registered conclusion is
transcribed unchanged. No canonical declaration is redefined.

Source-only draft: compilation and independent kernel replay are pending.
This is not an upstream reduction, a complete H3 proof, or a stock verdict.
-/

namespace E1052SessionB3e8.RegionBridge

open WitegForest WitegGenuineDispatch WitegDispatchElimination

/-- The original rejected-search obligation restricted to a predicate on w. -/
def RejectedSearchesIn (region : Nat → Prop) : Prop :=
  ∀ w : Nat, region w → 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
    WitegMaskTables.kept w = false →
    ∃ e : Nat, e ≤ 53 ∧
      ((searchMode w e .ordinary).unresolved = 0 ∨
       (searchMode w e .sixHoles).unresolved = 0)

/-- At one w, the original cover needs only the two membership-conditional closures. -/
theorem rejected_search_at_of_local_rows {w : Nat}
    (lo : 2626 ≤ w) (res : w % 4 = 1)
    (rej : WitegMaskTables.kept w = false)
    (ordinaryAt : w ∈ WitegRejectedCover.ordinaryRows →
      (searchMode w 53 .ordinary).unresolved = 0)
    (holesAt : w ∈ WitegRejectedCover.sixHoleRows →
      (searchMode w 53 .sixHoles).unresolved = 0) :
    ∃ e : Nat, e ≤ 53 ∧
      ((searchMode w e .ordinary).unresolved = 0 ∨
       (searchMode w e .sixHoles).unresolved = 0) := by
  refine ⟨53, Nat.le_refl _, ?_⟩
  rcases WitegRejectedCover.covers lo res rej with ho | hh
  · exact Or.inl (ordinaryAt ho)
  · exact Or.inr (holesAt hh)

/-- Assemble the regional rejection premise without requesting rows outside region. -/
theorem rejected_searches_in_of_local_rows {region : Nat → Prop}
    (ordinaryAt : ∀ w, region w → w ∈ WitegRejectedCover.ordinaryRows →
      (searchMode w 53 .ordinary).unresolved = 0)
    (holesAt : ∀ w, region w → w ∈ WitegRejectedCover.sixHoleRows →
      (searchMode w 53 .sixHoles).unresolved = 0) :
    RejectedSearchesIn region := by
  intro w hw lo _hi _prime res rej
  exact rejected_search_at_of_local_rows lo res rej
    (ordinaryAt w hw) (holesAt w hw)

/-- The exact inline canonical H3 assertion, with region w as one additional premise. -/
theorem registered_in_of_rejected_searches (region : Nat → Prop)
    (closed : RejectedSearchesIn region) :
    ∀ n w z s : ℕ, region w → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361) := by
  intro n w z s hw inputs lo large residue binary multiple height divisor
  obtain ⟨unit,rep,wlo,whi,zlo,forced,small⟩ := inputs
  obtain ⟨wp,_,w2⟩ := (rep w).mpr (Or.inl rfl)
  cases keptEq : WitegMaskTables.kept w with
  | true =>
    exact WitegSurvivorHeight.registered_survivor lo whi wp height divisor keptEq
  | false =>
    exfalso
    obtain ⟨e,he,search⟩ := closed w hw lo whi wp
      (WitegBoundedPrimeRank.residue_of_height (by omega) height divisor) keptEq
    have floor : 2^e ≤ z := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans large
    have hn : n≠0 := unit.2.ne'
    obtain ⟨zp,_,z2⟩ := (rep z).mpr (Or.inr rfl)
    have powerw : 2≤n.factorization w := (wp.pow_dvd_iff_le_factorization hn).mp w2
    have exponentW : 32≤n.factorization w := Nat.le_of_dvd (by omega) multiple
    have exponentZ : 2≤n.factorization z := (zp.pow_dvd_iff_le_factorization hn).mp z2
    have exponent2 : 128≤n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
    let stripped := fun p => OrdinaryProduct.strip w z (p+1)
    have root (mode : Mode) :
        ∃ ps, Live (makeConfig w e mode) z
          ((2^n.factorization 2+1)*(w^n.factorization w+1)*(z^n.factorization z+1))
          (2^n.factorization 2*w^n.factorization w*z^n.factorization z) stripped rootState ps :=
      ⟨WitegRegisteredStart.pending n w z,
        WitegRegisteredLive.initial (makeConfig w e mode) rfl unit rep wlo whi zlo forced small binary⟩
    rcases search with ordinary | holes
    · exact WitegDispatchElimination.ordinary (stripped:=stripped) ordinary floor
        exponent2 exponentW exponentZ (root .ordinary)
    · exact WitegDispatchElimination.sixHoles (stripped:=stripped) holes floor residue
        exponent2 exponentW exponentZ (root .sixHoles)

/-- The exact regional mathematical statement follows from closures at each current w. -/
theorem registered_in_of_local_rows (region : Nat → Prop)
    (ordinaryAt : ∀ w, region w → w ∈ WitegRejectedCover.ordinaryRows →
      (searchMode w 53 .ordinary).unresolved = 0)
    (holesAt : ∀ w, region w → w ∈ WitegRejectedCover.sixHoleRows →
      (searchMode w 53 .sixHoles).unresolved = 0) :
    ∀ n w z s : ℕ, region w → (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361) :=
  registered_in_of_rejected_searches region
    (rejected_searches_in_of_local_rows ordinaryAt holesAt)

end E1052SessionB3e8.RegionBridge
