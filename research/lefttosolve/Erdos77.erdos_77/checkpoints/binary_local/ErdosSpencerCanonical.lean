import ErdosSpencerArithmetic
import ErdosSpencerExternal
import RamseyBounds

namespace Erdos77Spencer

open Filter
open scoped Topology

/-- Spencer's local-lemma criterion transferred from its published
finite graph witness to the exact FormalConjectures diagonal Ramsey number. -/
theorem spencer_canonical {n k : ℕ}
    (h : 2*Real.exp 1*((k.choose 2*n.choose (k-2) : ℕ)+1)≤2^k.choose 2) :
    n<SimpleGraph.diagonalRamsey k :=by
  obtain ⟨G,red,blue⟩:=LovaszLocalLemma.ramsey_lower h
  apply Nat.lt_of_not_ge
  intro le
  exact (Erdos77Bounds.diagonalRamsey_property_of_card k (by simpa using le) G) ⟨red,blue⟩

theorem integer_spencer {n k : ℕ} (h : criterion n k) : n<SimpleGraph.diagonalRamsey k :=by
  have he : 2*Real.exp 1≤(6:ℝ) :=by linarith [Real.exp_one_lt_three]
  apply spencer_canonical
  calc
    _ ≤ (6:ℝ)*((k.choose 2*n.choose (k-2):ℕ)+1) :=mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ :=by unfold criterion at h;exact_mod_cast h

/-- Every coefficient below sqrt(2)/e in front of k(sqrt 2)^k holds
eventually for the actual canonical sequence of Erdős 77. -/
theorem canonical_spencer_prefactor (c : ℝ) (lo : 0<c) (hi : c<1) :
    ∀ᶠ k : ℕ in atTop,c*(k:ℝ)*(Real.sqrt 2)^(k+1)≤Real.exp 1*(SimpleGraph.diagonalRamsey k:ℝ) :=
  spencer_eventual SimpleGraph.diagonalRamsey Erdos77Bounds.le_diagonalRamsey
    (fun k _ valid=>Nat.lt_irrefl _ (integer_spencer valid)) c lo hi

end Erdos77Spencer

#print axioms LovaszLocalLemma.ramsey_lower
#print axioms Erdos77Spencer.spencer_canonical
#print axioms Erdos77Spencer.integer_spencer
#print axioms Erdos77Spencer.canonical_spencer_prefactor
