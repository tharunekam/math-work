import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-! In prime characteristic a square that is fixed by left multiplication gives a trace obstruction. -/
namespace Ramsey552.EndpointTrace
open Matrix

/-- If A²=J and AJ=J, every power at least two is J. Over the prime field,
a zero-trace A therefore forces J to have zero trace as well. -/
theorem trace_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [prime : Fact p.Prime] (A J : Matrix ι ι (ZMod p))
    (square : A^2=J) (stable : A*J=J) (nonzero : Matrix.trace J≠0) :
    Matrix.trace A≠0 := by
  have powers (r : ℕ) : A^(r+2)=J := by
    induction r with
    | zero => simpa only [Nat.zero_add] using square
    | succ r ih =>
      rw [Nat.succ_add,pow_succ',ih,stable]
  have large := prime.out.two_le
  have atPrime : A^p=J := by
    calc
      _ = A^((p-2)+2) := congrArg (fun n : ℕ => A^n) (by omega)
      _ = J := powers _
  intro zero
  have h := ZMod.trace_pow_card A
  rw [atPrime,zero,zero_pow prime.out.ne_zero] at h
  exact nonzero h

def ones (ι : Type*) (p : ℕ) : Matrix ι ι (ZMod p) := fun _ _ => 1

/-- For n=p²+p+1 the all-ones matrix has trace 1 in the prime field. -/
theorem at_order {p n : ℕ} [Fact p.Prime] (order : n=p*p+p+1)
    (A : Matrix (Fin n) (Fin n) (ZMod p))
    (square : A^2=ones (Fin n) p) (stable : A*ones (Fin n) p=ones (Fin n) p) :
    Matrix.trace A≠0 := by
  apply trace_ne_zero A (ones (Fin n) p) square stable
  have value : Matrix.trace (ones (Fin n) p)=(n : ZMod p) := by
    simp [Matrix.trace,ones]
  rw [value,order]
  simp [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self]

#print axioms trace_ne_zero
#print axioms at_order
end Ramsey552.EndpointTrace
