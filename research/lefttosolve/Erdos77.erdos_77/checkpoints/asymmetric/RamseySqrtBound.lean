import AsymmetricRamsey
import RamseySqrtAlgebra

namespace Erdos77Sqrt

/-- Every finite two-colour Ramsey avoider obeys the closed quadratic bound. -/
theorem explicit_avoider_order {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k l : ℕ}
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree l) :
    Fintype.card V ≤ endpoint (SimpleGraph.classicalRamsey (k-2) l)
      (SimpleGraph.classicalRamsey k (l-2)) + 1 := by
  let N := Fintype.card V
  let A := SimpleGraph.classicalRamsey (k-2) l
  let B := SimpleGraph.classicalRamsey k (l-2)
  change N ≤ endpoint A B + 1
  by_cases hN : 0 < N
  · have h := Erdos77Asymmetric.asymmetric_avoider_order G hk hl hN hG hC
    change 3*((N:ℤ)-1)*(((N:ℤ)-1)-2*((A:ℤ)+(B:ℤ))) ≤ ((A:ℤ)-(B:ℤ))^2 at h
    have hcast : ((N-1:ℕ):ℤ) = (N:ℤ)-1 := by omega
    rw [←hcast] at h
    have hu := (scalar_iff A B (N-1)).mp h
    omega
  · omega

/-- Direct integer-square-root upper bound with no search over candidate orders. -/
theorem explicit_ramsey_bound {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) :
    SimpleGraph.classicalRamsey k l ≤ endpoint (SimpleGraph.classicalRamsey (k-2) l)
      (SimpleGraph.classicalRamsey k (l-2)) + 2 := by
  let R := SimpleGraph.classicalRamsey k l
  let A := SimpleGraph.classicalRamsey (k-2) l
  let B := SimpleGraph.classicalRamsey k (l-2)
  change R ≤ endpoint A B + 2
  by_cases hR : R ≤ 2
  · omega
  · have h := Erdos77Asymmetric.exact_asymmetric_recurrence hk hl
    change 3*(((R:ℤ)-1)-1)*((((R:ℤ)-1)-1)-2*((A:ℤ)+(B:ℤ))) ≤ ((A:ℤ)-(B:ℤ))^2 at h
    have hcast : ((R-2:ℕ):ℤ) = ((R:ℤ)-1)-1 := by omega
    rw [←hcast] at h
    have hu := (scalar_iff A B (R-2)).mp h
    omega

/-- Upper bounds for both smaller Ramsey numbers suffice as inputs. -/
theorem explicit_ramsey_bound_of_caps {k l A B : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    (ha : SimpleGraph.classicalRamsey (k-2) l ≤ A)
    (hb : SimpleGraph.classicalRamsey k (l-2) ≤ B) :
    SimpleGraph.classicalRamsey k l ≤ endpoint A B + 2 :=
  (explicit_ramsey_bound hk hl).trans (Nat.add_le_add_right (endpoint_mono ha hb) 2)

end Erdos77Sqrt

#print axioms Erdos77Sqrt.explicit_avoider_order
#print axioms Erdos77Sqrt.explicit_ramsey_bound
#print axioms Erdos77Sqrt.explicit_ramsey_bound_of_caps
