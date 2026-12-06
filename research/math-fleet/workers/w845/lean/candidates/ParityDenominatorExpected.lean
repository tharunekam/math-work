import OMAStatements.S_mo_151173
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum

def W28Expected : Prop :=
  ∀ x : Polynomial (ZMod 2), (∏ k ∈ Finset.Icc 1 9, (1 - x ^ k)) ∣ 1 - x ^ 10080
