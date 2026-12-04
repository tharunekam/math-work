module

public import Odd8Defs
public import Sextuple
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

@[expose] public section
namespace JSP801.OddEight
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

theorem five_coefficients {a b c d e u v w s t : ℤ}
    (p : 0<a) (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (oa : a%2=1) (ob : b%2=1) (oc : c%2=1) (od : d%2=1) (oe : e%2=1)
    (free : ¬ FiveCollision a b c d e)
    (hu : u = -1 ∨ u = 0 ∨ u = 1) (hv : v = -1 ∨ v = 0 ∨ v = 1)
    (hw : w = -1 ∨ w = 0 ∨ w = 1) (hs : s = -1 ∨ s = 0 ∨ s = 1)
    (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (eq : u*a + v*b + w*c + s*d + t*e = 0) :
    u=0 ∧ v=0 ∧ w=0 ∧ s=0 ∧ t=0 := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · omega
  · exact False.elim (free (Or.inr (Or.inl (by omega))))
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inl (by omega)))
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inl (by omega)))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inl (by omega)))))
  · omega
  · exact False.elim (free (Or.inl (by omega)))
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · omega
  · omega
  · omega
  · exact False.elim (free (Or.inr (Or.inl (by omega))))
  · omega
  · exact False.elim (free (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · omega
  · omega
  · omega
  · omega
  · omega

/-- A sorted positive odd quintet without the ten listed quartic relations
has distinct subset sums for all its 32 subsets. -/
theorem independent_five {a b c d e : ℤ} (p : 0<a) (ab : a < b) (bc : b < c)
    (cd : c < d) (de : d < e) (oa : a%2=1) (ob : b%2=1) (oc : c%2=1)
    (od : d%2=1) (oe : e%2=1) (free : ¬ FiveCollision a b c d e) :
    SignedIndependent ![a,b,c,d,e] := by
  intro z hz eq i
  have sum : z 0 * a + z 1 * b + z 2 * c + z 3 * d + z 4 * e = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using eq
  have h := five_coefficients p ab bc cd de oa ob oc od oe free
    (hz 0) (hz 1) (hz 2) (hz 3) (hz 4) sum
  fin_cases i <;> simp_all

#print axioms independent_five
end JSP801.OddEight
