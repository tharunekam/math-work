prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace DenseSidon.MixedRadix

/-- The envelope for the two quotients and the free smaller label does not give
a saved exponent at density 5/12, the density needed for integer parameter 12.
Both heights are exact squares, and the smaller-height inequality is strict.
The theorem concerns this counting envelope only. -/
theorem degree_twelve_envelope_fails (n : Nat) (hn : 0<n) :
    ∃ K l U V B : Nat, n≤l ∧ l<K ∧
      7*(l*l)<5*(K*K) ∧
      12*(U+l*l)≤5*(K*K+l*l) ∧ 12*(V+K*K)≤5*(K*K)+12*(l*l) ∧
      12*B≤5*(l*l) ∧ 5*(K*K)+4752*(n*n)≤12*(U+V+B) := by
  refine ⟨228*n,192*n,156*(n*n),6540*(n*n),15360*(n*n),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    have positive := Nat.mul_pos hn hn
    try simp only [Nat.mul_assoc,Nat.mul_left_comm n,Nat.mul_add]
    omega

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.degree_twelve_envelope_fails
