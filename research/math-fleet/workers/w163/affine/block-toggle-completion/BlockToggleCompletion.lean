import Mathlib

namespace W163.BlockToggleCompletion

def defect {R : Type*} [Ring R] (p : R) : R := p*p-p

theorem defect_add_idem {R : Type*} [Ring R] (p e : R)
    (he : e*e=e) :
    defect (p+e)-defect p = p*e+e*p := by
  unfold defect
  calc
    (p+e)*(p+e)-(p+e)-(p*p-p) =
        p*e+e*p+(e*e-e) := by noncomm_ring
    _ = p*e+e*p := by rw [he, sub_self, add_zero]

theorem offdiag_decompose {R : Type*} [Ring R] (p e : R) :
    p*e+e*p =
      e*p*(1-e)+(1-e)*p*e+(e*p*e+e*p*e) := by
  noncomm_ring

theorem offdiag_char_two {R : Type*} [Ring R] (p e : R)
    (h₂ : ∀ a : R, a+a=0) :
    p*e+e*p = e*p*(1-e)+(1-e)*p*e := by
  rw [offdiag_decompose p e, h₂ (e*p*e), add_zero]

theorem square_root_isotropic {V : Type*} (B : V → V → ZMod 2)
    (T : V → V) (h : ∀ x y, B (T x) y = B x (T y))
    (ha : ∀ x, B x x=0) (v : V) :
    B v (T (T v))=0 := by
  rw [← h v (T v), ha]

theorem mean_cut_budget (n k total : ℕ)
    (h : n*(2*k) ≤ 2*total) : n*k ≤ total := by
  have he : n*(2*k)=2*(n*k) := by ring
  rw [he] at h
  omega

theorem completion_budget (k b anchor rest cross total : ℕ)
    (ha : anchor ≤ 2*k*min k b)
    (hr : rest ≤ 2*k) (hc : cross ≤ 2*k)
    (ht : total ≤ anchor+rest+cross) :
    total ≤ 2*(k*min k b+2*k) := by
  calc
    total ≤ 2*k*min k b+2*k+2*k := by omega
    _ = 2*(k*min k b+2*k) := by ring

#print axioms defect_add_idem
#print axioms offdiag_decompose
#print axioms offdiag_char_two
#print axioms square_root_isotropic
#print axioms mean_cut_budget
#print axioms completion_budget

end W163.BlockToggleCompletion
