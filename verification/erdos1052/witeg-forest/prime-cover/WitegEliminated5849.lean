prelude
import WitegHiddenDonor5849
import WitegHiddenSum

namespace WitegEliminated5849
open WitegForest WitegTerminalLevel5849 WitegGenuineDispatch WitegRealized5849

/-- The registered 5849 row satisfies the analytic terminal mass bound at
all reachable levels. Each true donor is charged once to its own exponent box. -/
theorem hidden_mass {c : Config} {z m d : Nat} {stripped : Nat→Nat}
    (base : c.w=5849) (hz : 2^53≤z) (strict : d<m) : HiddenMass c z m d stripped := by
  intro s ps live l _ eff
  let xs := omitted stripped ps (2^l.exponent)
  have choose (p : Nat) (hp : p∈xs) : ∃ x : WitegHiddenBoxes.Index,
      p+1=WitegHiddenBoxes.val 5849 z x ∧ WitegHiddenBoxes.omitted 100 5 x := by
    obtain ⟨k,i,j,hk,form,off⟩ := WitegHiddenDonor5849.exponents base strict live eff hp
    refine ⟨(k-1,i,j),?_,?_⟩
    · change p+1=2^(k-1+1)*(5849^i*z^j)
      rw [show k-1+1=k by omega,←Nat.mul_assoc]
      exact form
    · change 0<j ∨ 5<i ∨ 100≤k-1
      rcases off with hj | ⟨_,hi⟩ | ⟨_,_,hK⟩
      · exact Or.inl hj
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (by omega))
  have bounded := WitegHiddenSum.hidden_mass (by decide : 1<5849) (by decide +kernel : 1<2^53) hz
    (WitegHiddenDonor5849.distinct live) choose
  change WitegTerminalEuler.mass xs ≤ BudgetGeometric.budget (ConfigBudget.kLimit (2^53))
    (ConfigBudget.iLimit 5849 (2^53)) (1/(5849:Rat)) (1/((2^53:Nat):Rat))
  exact bounded

/-- Exclude the genuine root of the complete 130-node 5849 row, with its
actual repeated-prime multiplier and without a residual price assumption. -/
theorem excludes {c : Config} {z a f g : Nat} {stripped : Nat→Nat} (base : c.w=5849)
    (hz : 2^53≤z) (ha : 128≤a) (hf : 32≤f) (hg : 2≤g) :
    ¬Realized c z (repeatedNum z a f g) (repeatedDen z a f g) stripped ⟨2048,[31,223,607],Fraction.one⟩ := by
  have strict (u v t : Nat) : u*v*t < (u+1)*(v+1)*(t+1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.le_succ u) (Nat.le_succ v)))
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self t) (Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v)))
  exact WitegTerminalLevel5849.excludes base hz ha hf hg (hidden_mass base hz (strict _ _ _))

#print axioms hidden_mass
#print axioms excludes
end WitegEliminated5849
