import lemmas.DominantBlock
import lemmas.SquareAdditiveFactorPairs

namespace SquareAdditiveSearch

theorem clearedGapFactors {p k h D u v : Nat} (hp : 0 < p) (hh : 0 < h)
    (hD : 0 < D) (eqn : v^2 = u^2 + D*(p^k*h)^2) :
    u < v ∧ (v-u)*(v+u) = p^(2*k)*(D*h^2) := by
  have hN : 0 < D*(p^k*h)^2 := Nat.mul_pos hD (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hp) hh) (n:=2))
  have pair := (canonicalFactors hN).mp (show v^2-u^2=D*(p^k*h)^2 by omega)
  obtain ⟨hr,_,prod,_⟩ := mem_factorPairs.mp pair
  have exp_eq : (p^k)^2=p^(2*k) := by rw [← Nat.pow_mul, Nat.mul_comm k 2]
  have scale : D*(p^k*h)^2 = p^(2*k)*(D*h^2) := by
    rw [Nat.mul_pow, exp_eq]
    ac_rfl
  exact ⟨by omega, prod.trans scale⟩

/-- For integer gaps 0 < D < E in three retained columns with cleared
    roots u,v,w, no odd prime-power part of the common denominator may
    dominate the cofactor h by more than the square root of the span E.
    The row offset itself may have either sign. -/
theorem dominant_denominator_bound {p k h D E u v w : Nat}
    (prime : 1<p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p)
    (odd : p%2=1) (unit : p.Coprime u) (hh : 0 < h) (hD : 0 < D) (de : D < E)
    (first : v^2=u^2+D*(p^k*h)^2) (second : w^2=u^2+E*(p^k*h)^2) :
    p^(2*k) ≤ E*h^2 := by
  have hp : 0 < p := Nat.lt_trans Nat.zero_lt_one prime.1
  obtain ⟨uv,fv⟩ := clearedGapFactors hp hh hD first
  obtain ⟨uw,fw⟩ := clearedGapFactors hp hh (by omega : 0 < E) second
  have divv := primePowerSigned (k:=k) prime odd unit (Nat.le_of_lt uv)
    (show p^(2*k) ∣ (v-u)*(v+u) from ⟨_,fv⟩)
  have divw := primePowerSigned (k:=k) prime odd unit (Nat.le_of_lt uw)
    (show p^(2*k) ∣ (w-u)*(w+u) from ⟨_,fw⟩)
  have strict := Nat.mul_lt_mul_of_pos_right de (Nat.pow_pos hh (n:=2))
  have bound := common_root_block_bound (Nat.pow_pos hp) uv uw
    (Nat.ne_of_lt strict) fv fw divv divw
  simpa only [Nat.max_eq_right (Nat.le_of_lt strict)] using bound

/-- The reduced denominator q of any three fixed integer columns, when q
    is an odd prime power, satisfies q² ≤ the span of those columns. -/
theorem pure_prime_power_cap {p k D E u v w : Nat}
    (prime : 1<p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p)
    (odd : p%2=1) (unit : p.Coprime u) (hD : 0 < D) (de : D < E)
    (first : v^2=u^2+D*(p^k)^2) (second : w^2=u^2+E*(p^k)^2) :
    (p^k)^2 ≤ E := by
  have b := dominant_denominator_bound (k:=k) (h:=1) prime odd unit
    (by decide) hD de (by simpa using first) (by simpa using second)
  have eq : (p^k)^2=p^(2*k) := by rw [← Nat.pow_mul, Nat.mul_comm k 2]
  simpa [eq] using b

end SquareAdditiveSearch

#print axioms SquareAdditiveSearch.dominant_denominator_bound
#print axioms SquareAdditiveSearch.pure_prime_power_cap
