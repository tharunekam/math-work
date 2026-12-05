import ErdosSpencerArithmetic
import ErdosRamseyModel
import ProbMethodCombinatorics.LocalLemma

namespace Erdos77Spencer

open Filter
open scoped Topology

/-- Independent transfer of Zhao textbook Theorem 1.1.9 from the
published Choir Lean formalization with its own finite Ramsey minimum. -/
theorem choir_spencer {n k : ℕ} (hk : 2≤k)
    (hyp : Real.exp 1*(2*((k.choose 2*n.choose (k-2) : ℕ):ℝ)+2)≤2^(k.choose 2)) :
    n<SimpleGraph.diagonalRamsey k :=by
  rw [←Erdos77Model.ramseyNumber_eq]
  exact ProbMethodCombinatorics.lt_ramseyNumber_of_local_lemma n k hk hyp

theorem choir_integer {n k : ℕ} (hk : 2≤k) (ok : criterion n k) :
    n<SimpleGraph.diagonalRamsey k :=by
  let D : ℝ:=((k.choose 2*n.choose (k-2) : ℕ):ℝ)
  have he : 2*Real.exp 1≤(6:ℝ):=by linarith [Real.exp_one_lt_three]
  apply choir_spencer hk
  change Real.exp 1*(2*D+2)≤_
  calc
    _ = (2*Real.exp 1)*(D+1) :=by ring
    _ ≤ 6*(D+1) :=mul_le_mul_of_nonneg_right he (by dsimp only [D];positivity)
    _ ≤ _ :=by dsimp only [D];unfold criterion at ok;exact_mod_cast ok

theorem choir_spencer_prefactor (c : ℝ) (lo : 0<c) (hi : c<1) :
    ∀ᶠ k : ℕ in atTop,c*(k:ℝ)*(Real.sqrt 2)^(k+1)≤Real.exp 1*(SimpleGraph.diagonalRamsey k:ℝ) :=
  spencer_eventual SimpleGraph.diagonalRamsey Erdos77Bounds.le_diagonalRamsey
    (fun k large valid=>Nat.lt_irrefl _ (choir_integer (by omega : 2≤k) valid)) c lo hi

end Erdos77Spencer

#print axioms ProbMethodCombinatorics.lt_ramseyNumber_of_local_lemma
#print axioms Erdos77Spencer.choir_spencer
#print axioms Erdos77Spencer.choir_integer
#print axioms Erdos77Spencer.choir_spencer_prefactor
