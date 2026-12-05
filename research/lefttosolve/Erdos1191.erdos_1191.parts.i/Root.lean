import FormalConjectures.ErdosProblems.«1191»

/-! # The exact density in Erdős 1191(i) -/

open Filter Real

namespace W69

/-- The upstream type, including its original quantifiers and codomain. -/
abbrev RootStatement : Prop := type_of% @Erdos1191.erdos_1191.parts.i

noncomputable def score (A : Set ℕ) (x : ℕ) : ENNReal :=
  ENNReal.ofReal ((A ∩ Set.Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) *
    log x ^ (1 / 2 : ℝ))

theorem root_iff :
    RootStatement ↔ ∀ A : Set ℕ, A.Infinite → IsSidon A →
      liminf (score A) atTop = 0 := Iff.rfl

end W69
