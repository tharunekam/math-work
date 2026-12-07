import RamseyTraceGeneric
import RamseyOverlapRatio
import RamseyAllTraceCore

namespace Erdos77AllTrace

open SimpleGraph

private theorem choose_fast {n t : ℕ} (size : t≤n) :
    n.choose t=(n-t+1).ascFactorial t/t.factorial := by
  have h := Nat.choose_eq_asc_factorial_div_factorial (n-t) t
  rwa [Nat.sub_add_cancel size] at h

/-- Six endpoint computations cover every index below the first complete
analytic block. Only descending-length products of at most four factors
are needed to evaluate the binomial coefficients. -/
theorem small_indices (k : ℕ) (small : k<125) :
    k.choose (k/25)*(k+k/25).choose (k/25)≤2^((k-2)/2) := by
  have segment (t l u : ℕ) (lo : l≤k) (hi : k≤u) (quot : k/25=t)
      (bound : u.choose t*(u+t).choose t ≤ 2^((l-2)/2)) :
      k.choose (k/25)*(k+k/25).choose (k/25)≤2^((k-2)/2) := by
    rw [quot]
    exact (Nat.mul_le_mul (Nat.choose_le_choose t hi) (Nat.choose_le_choose t (by omega))).trans
      (bound.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  by_cases a : k<25
  · have zero : k/25=0 := by omega
    simp only [zero,Nat.choose_zero_right,Nat.one_mul]
    exact Nat.pow_pos (by decide)
  by_cases b : k<40
  · apply segment 1 25 39 (by omega) (by omega) (by omega)
    rw [choose_fast (by decide : 1≤39),choose_fast (by decide : 1≤39+1)]
    decide
  by_cases c : k<50
  · apply segment 1 40 49 (by omega) (by omega) (by omega)
    rw [choose_fast (by decide : 1≤49),choose_fast (by decide : 1≤49+1)]
    decide
  by_cases d : k<75
  · apply segment 2 50 74 (by omega) (by omega) (by omega)
    rw [choose_fast (by decide : 2≤74),choose_fast (by decide : 2≤74+2)]
    decide
  by_cases e : k<100
  · apply segment 3 75 99 (by omega) (by omega) (by omega)
    rw [choose_fast (by decide : 3≤99),choose_fast (by decide : 3≤99+3)]
    decide
  apply segment 4 100 124 (by omega) (by omega) (by omega)
  rw [choose_fast (by decide : 4≤124),choose_fast (by decide : 4≤124+4)]
  decide

theorem uniform_cost (k : ℕ) :
    k.choose (k/25)*(k+k/25).choose (k/25)≤2^((k-2)/2) := by
  by_cases small : k<125
  · exact small_indices k small
  have l := Erdos77Traces.choose_tilted 24 (k-k/25) (k/25)
  rw [show k-k/25+k/25=k by omega] at l
  exact cost_after_five_blocks k _ _ (by omega) l (Erdos77Traces.choose_tilted 25 k (k/25))

theorem uniform_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2≤k) (v : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    G.degree v≤27*(diagonalRamsey k-1) := by
  classical
  have cost : k.choose (k/25)*(k+k/25).choose (k/25)≤diagonalRamsey k-1 := by
    by_cases four : 4≤k
    · have low := Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) k (by omega) (by omega)
      have upper := uniform_cost k
      omega
    · have zero : k/25=0 := by omega
      simp only [zero,Nat.choose_zero_right,Nat.one_mul]
      have lower := Erdos77Bounds.le_diagonalRamsey k
      omega
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
    Erdos77Traces.degree_cap_of_cost G (q:=25) (t:=k/25) (by omega) (by omega) cost v red blue

/-- A single explicit multiplier bounds every positive consecutive
diagonal Ramsey ratio. Both Ramsey numbers are the pinned physical definitions. -/
theorem every_positive_successor {k : ℕ} (positive : 0<k) :
    26*diagonalRamsey (k+1)≤729*diagonalRamsey k := by
  by_cases two : 2≤k
  · apply Erdos77Overlap.ratio_from_degree k 27 two (by decide)
    intro n G _ v red blue
    exact uniform_degree G two v red blue
  · have key : k=1 := by omega
    subst k
    have upper : diagonalRamsey (1+1)≤2 := Erdos77Rules.classicalRamsey_choose 1 1
    have lower := Erdos77Bounds.le_diagonalRamsey 1
    omega

end Erdos77AllTrace

#print axioms Erdos77AllTrace.small_indices
#print axioms Erdos77AllTrace.uniform_cost
#print axioms Erdos77AllTrace.uniform_degree
#print axioms Erdos77AllTrace.every_positive_successor
