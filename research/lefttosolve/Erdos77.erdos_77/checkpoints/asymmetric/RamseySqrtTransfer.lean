prelude
import RamseySqrtResidual

namespace Erdos77Sqrt

/-- Transfer a nonempty-graph bound to all natural orders, retaining the empty case. -/
theorem order_of_quadratic (N A B : Nat)
    (h : 0 < N → 3*((N:Int)-1)*(((N:Int)-1)-2*((A:Int)+(B:Int))) ≤ ((A:Int)-(B:Int))^2) :
    N ≤ endpoint A B + 1 := by
  by_cases hN : 0 < N
  · have q := h hN
    have hcast : ((N-1:Nat):Int) = (N:Int)-1 := by omega
    rw [←hcast] at q
    have hu := (scalar_iff A B (N-1)).mp q
    omega
  · omega

/-- Apply the quadratic recurrence at the critical order R-1, including small natural inputs. -/
theorem ramsey_of_quadratic (R A B : Nat)
    (h : 3*(((R:Int)-1)-1)*((((R:Int)-1)-1)-2*((A:Int)+(B:Int))) ≤ ((A:Int)-(B:Int))^2) :
    R ≤ endpoint A B + 2 := by
  by_cases hR : R ≤ 2
  · omega
  · have hcast : ((R-2:Nat):Int) = ((R:Int)-1)-1 := by omega
    rw [←hcast] at h
    have hu := (scalar_iff A B (R-2)).mp h
    omega

/-- With a uniform residual the graph order lies in the translated degree interval,
and its very existence certifies that the available residual budget has not been exceeded. -/
theorem order_interval_of_residual {N A B M : Nat} (hN : 0 < N)
    (h : 3*((N:Int)-1)*(((N:Int)-1)-2*((A:Int)+(B:Int))) + (M:Int) ≤ ((A:Int)-(B:Int))^2) :
    M ≤ radicand A B ∧ A+B-residualRadius A B M+1 ≤ N ∧ N ≤ A+B+residualRadius A B M+1 := by
  have hcast : ((N-1:Nat):Int) = (N:Int)-1 := by omega
  rw [←hcast] at h
  have ⟨budget,lo,hi⟩ := (residual_iff A B M (N-1)).mp h
  exact ⟨budget, by omega, by omega⟩

end Erdos77Sqrt

#print axioms Erdos77Sqrt.order_of_quadratic
#print axioms Erdos77Sqrt.ramsey_of_quadratic
#print axioms Erdos77Sqrt.order_interval_of_residual
