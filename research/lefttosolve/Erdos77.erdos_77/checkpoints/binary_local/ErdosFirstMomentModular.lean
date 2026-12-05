import ErdosFirstMomentFinite
import RamseyWidthGraph

/-! A critical graph at level k cannot have a uniformly bounded modular
substitution width. The threshold uses the literal FormalConjectures
diagonal Ramsey number and the classical Erdős first-moment bound. -/

namespace Erdos77Modular

/-- If every quotient in a decomposition has at most 2^d pieces and
the final two clique caps are k−1, critical order forces t≤2md whenever
2t+2≤k and k−1≤2^m. This applies to arbitrarily deep decompositions. -/
theorem critical_width_exponent {k m d t : ℕ} {G : Block} (built : WidthGraph d G)
    (red : Cap G true (k-1)) (blue : Cap G false (k-1))
    (critical : SimpleGraph.diagonalRamsey k≤order G+1)
    (positive : 0<t) (scale : 2*t+2≤k) (ceiling : k-1≤2^m) :
    t≤(m+m)*d := by
  have first := Erdos77FirstMoment.two_pow_lt_diagonalRamsey t k positive scale
  have lower : 2^t≤order G := by omega
  have upper : order G≤2^((m+m)*d) := by
    calc
      order G≤((k-1)*(k-1))^d := modular_capped_order built _ _ red blue
      _ ≤ ((2^m)*(2^m))^d := Nat.pow_le_pow_left (Nat.mul_le_mul ceiling ceiling) d
      _ = 2^((m+m)*d) := by rw [Nat.pow_mul,Nat.pow_add]
  by_contra! small
  exact (Nat.not_lt_of_ge (Nat.le_trans lower upper)) (Nat.pow_lt_pow_right (by decide) small)

/-- At the explicit levels k=2·2^m+2, the exponent of an allowable
uniform bound on quotient arity has to grow at least as 2^m/(2m+4). -/
theorem dyadic_critical_width (m d : ℕ) {G : Block} (built : WidthGraph d G)
    (red : Cap G true (2*2^m+1)) (blue : Cap G false (2*2^m+1))
    (critical : SimpleGraph.diagonalRamsey (2*2^m+2)≤order G+1) :
    2^m≤((m+2)+(m+2))*d := by
  apply critical_width_exponent (k:=2*2^m+2) built red blue critical (Nat.pow_pos (by decide))
    (Nat.le_refl _)
  have p : 0<2^m := Nat.pow_pos (by decide)
  rw [Nat.pow_add,show (2:ℕ)^2=4 by decide]
  omega

end Erdos77Modular

#print axioms Erdos77Modular.critical_width_exponent
#print axioms Erdos77Modular.dyadic_critical_width
