import WitegEliminated5849
import WitegRegisteredLive

/-! Exclude the repeated-prime base 5849 under the exact hypotheses of the registered H3 step. -/

namespace WitegRegistered5849
open WitegForest

/-- For the registered base 5849, the unitary-perfect integer itself is
impossible. All exponents and donors here come from the factorization of n. -/
theorem excludes {n z : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=5849 ∨ q=z)
    (large : 2^53 ≤ z) (forced : ∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n)
    (small : ∀ q,q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (binary : 128≤padicValNat 2 n) (multiple : 32∣n.factorization 5849) : False := by
  have hn : n≠0 := unit.2.ne'
  obtain ⟨wp,_,w2⟩ := (rep 5849).mpr (Or.inl rfl)
  obtain ⟨zp,_,z2⟩ := (rep z).mpr (Or.inr rfl)
  have wf : 2≤n.factorization 5849 := (wp.pow_dvd_iff_le_factorization hn).mp w2
  have zg : 2≤n.factorization z := (zp.pow_dvd_iff_le_factorization hn).mp z2
  have expw : 32≤n.factorization 5849 := Nat.le_of_dvd (by omega) multiple
  have exp2 : 128≤n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  let c := makeConfig 5849 53 .ordinary
  have base : c.w=5849 := rfl
  have live := WitegRegisteredLive.initial c base unit rep (by decide) (by decide)
    ((by decide : 54525953≤(2^53:ℕ)).trans large) forced small binary
  exact (WitegEliminated5849.excludes (stripped:=fun p => OrdinaryProduct.strip 5849 z (p+1))
    base large exp2 expw zg) ⟨WitegRegisteredStart.pending n 5849 z,live⟩

/-- The exact registered H3 implication specialized only at w = 5849;
the mask, rank expression, side conditions, and conclusion are unchanged. -/
theorem registered_case : ∀ n z s : ℕ,
    let w : ℕ := 5849
    (Erdos1052.IsUnitaryPerfect n ∧
    (∀ q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=w ∨ q=z) ∧
    2100≤w ∧ w≤24989 ∧ 54525953≤z ∧
    (∀ q∈([3,5,7,19,31,223,607] : List ℕ),q∣n) ∧
    (∀ q,q.Prime → q∣n → q<2100 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) →
    2626≤w → 2^53≤z → z%3=2 → 128≤padicValNat 2 n → 32∣n.factorization w →
    1≤ s → 2^(s+1)∣w-1 → Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032 ((List.range w).countP (fun q => decide (2626≤q ∧ q%4=1 ∧ q.Prime)))=true ∧ s≤9 ∧ (8≤ s → w∈([7681,11777,13313,15361] : List ℕ)) ∧ (9≤ s → w=13313 ∨ w=15361) := by
  intro n z s
  dsimp only
  intro assumptions _ large _ binary multiple _ _
  obtain ⟨unit,rep,_,_,_,forced,small⟩ := assumptions
  exact (excludes unit rep large forced small binary multiple).elim

#print axioms excludes
#print axioms registered_case
end WitegRegistered5849
