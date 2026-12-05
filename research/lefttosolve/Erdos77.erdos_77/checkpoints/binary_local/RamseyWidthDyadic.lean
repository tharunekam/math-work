import RamseyWidthQuantile
import RamseyWidthMomentTail
import RamseyWidthGraph

namespace Erdos77Modular

private theorem pair_weight {n : ℕ} (B : Fin n→Block) (H : Fin n→Fin n→Bool)
    (sym : ∀i j,H i j=H j i) (i j : Fin n) (ne : i≠j) :
    cliqueWeight (B i)+cliqueWeight (B j)≤cliqueWeight (join n B H) := by
  let r:=maxSize (join n B H) true
  let b:=maxSize (join n B H) false
  have colored:=pair_color_bound B H sym i j ne
  cases c:H i j with
  | false =>
    rw [c] at colored
    calc
      cliqueWeight (B i)+cliqueWeight (B j)≤r*maxSize (B i) false+r*maxSize (B j) false :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (child_bound B H i true)) (Nat.mul_le_mul_right _ (child_bound B H j true))
      _ = r*(maxSize (B i) false+maxSize (B j) false) := (Nat.mul_add _ _ _).symm
      _ ≤r*b := Nat.mul_le_mul_left r colored
  | true =>
    rw [c] at colored
    calc
      cliqueWeight (B i)+cliqueWeight (B j)≤maxSize (B i) true*b+maxSize (B j) true*b :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (child_bound B H i false)) (Nat.mul_le_mul_left _ (child_bound B H j false))
      _ = (maxSize (B i) true+maxSize (B j) true)*b := (Nat.add_mul _ _ _).symm
      _ ≤r*b := Nat.mul_le_mul_right b colored

/-- The exact upper-tail Ramsey threshold improves the uniform
modular substitution bound for arbitrary decomposition depth. -/
theorem graph_quantile_moment {D : ℕ} {G : Block} (built : WidthGraph D G) (j e : ℕ)
    (pos : 0<j) (arity : 2*2^D≤j^e) (ramsey : 2*SimpleGraph.diagonalRamsey j≤2^e) :
    order G≤(cliqueWeight G)^(e+1) := by
  induction built with
  | atom =>
    have unitBound:=modular_order (WidthGraph.atom : WidthGraph 1 singleton)
    have one : 0<cliqueWeight singleton := by simpa [order,singleton,cliqueWeight] using unitBound
    exact Nat.pow_pos one
  | form n B H width sym _ ih =>
    calc
      order (join n B H)=∑i,order (B i) := fnSum_eq_univ n (fun i=>order (B i))
      _ ≤∑i,(cliqueWeight (B i))^(e+1) := Finset.sum_le_sum (fun i _ => ih i)
      _ ≤(cliqueWeight (join n B H))^(e+1) := quantile_moment _ _ j e pos
        (fun i=>Nat.mul_le_mul (child_bound B H i true) (child_bound B H i false))
        (pair_weight B H sym) ((Nat.mul_le_mul_left _ width).trans arity)
        ((Nat.mul_le_mul_left _ (weight_quantile B H sym j pos).le).trans ramsey)

/-- For quotient arity ≤2^D where D+1≤a(2·2^a+1), the exponent is
only 2·2^a+2. The substitution depth and changing quotients are unrestricted. -/
theorem graph_quantile_dyadic {D : ℕ} {G : Block} (built : WidthGraph D G) (a : ℕ)
    (enough : D+1≤a*(2*2^a+1)) : order G≤(cliqueWeight G)^(2*2^a+2) := by
  apply graph_quantile_moment built (2^a) (2*2^a+1) (Nat.pow_pos (by decide))
  · calc
      2*2^D=2^(D+1) := by rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ 2^(a*(2*2^a+1)) := Nat.pow_le_pow_right (by decide) enough
      _ = (2^a)^(2*2^a+1) := Nat.pow_mul _ _ _
  · calc
      2*SimpleGraph.diagonalRamsey (2^a)≤2*4^(2^a) :=
        Nat.mul_le_mul_left _ (Erdos77Bounds.diagonalRamsey_le_four_pow _)
      _ = 2^(2*2^a+1) := by rw [Nat.pow_succ,Nat.pow_mul,show (2:ℕ)^2=4 by decide,Nat.mul_comm]

end Erdos77Modular

#print axioms Erdos77Modular.graph_quantile_moment
#print axioms Erdos77Modular.graph_quantile_dyadic
