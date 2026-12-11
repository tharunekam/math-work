import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Signed propagation for an arbitrary balanced label cut. -/
theorem odd_label_balanced_propagation {ι : Type*} [Fintype ι]
    (A L : ι → ι → ℤ) (f z v vc w : ι → ℤ) (a : ℤ)
    (hf : ∀ i, (∑ j, A i j*f j)=2*(z i+v i))
    (hzv : ∀ i, (∑ j, A i j*(z j+v j))=a*f i-w i)
    (hgram : ∀ i, (∑ j, A i j*(∑ k, A j k*(z k+v k))) =
      (2*a+1)*z i+2*a*v i-vc i-(∑ j, L i j*v j))
    (i : ι) :
    (∑ j, A i j*w j) = -z i+vc i+(∑ j, L i j*v j) := by
  have h := hgram i
  simp_rw [hzv] at h
  have heq : (∑ j, A i j*(a*f j-w j)) =
      a*(∑ j, A i j*f j)-(∑ j, A i j*w j) := by
    calc
      _ = ∑ j, (a*(A i j*f j)-A i j*w j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [heq,hf i] at h
  linarith only [h]

/-- Symmetry transfers a finite adjacency operator between signed vectors. -/
theorem odd_label_dot_sym {ι : Type*} [Fintype ι]
    (A : ι → ι → ℤ) (f g : ι → ℤ)
    (hsym : ∀ i j, A i j=A j i) :
    (∑ i, f i*(∑ j, A i j*g j)) =
      ∑ i, (∑ j, A i j*f j)*g i := by
  calc
    _ = ∑ i, ∑ j, f i*(A i j*g j) := by simp_rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, (A j i*f i)*g j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hsym i j]
      ring
    _ = _ := by simp_rw [Finset.sum_mul]

/-- Exact signed quadratic ledger from the two actual adjacency equations. -/
theorem odd_label_signed_norm_ledger {ι : Type*} [Fintype ι]
    (A L : ι → ι → ℤ) (f z v vc w : ι → ℤ) (a : ℤ)
    (hsym : ∀ i j, A i j=A j i)
    (hazv : ∀ i, (∑ j, A i j*z j)+(∑ j, A i j*v j)=a*f i-w i)
    (haw : ∀ i, (∑ j, A i j*w j) = -z i+vc i+(∑ j, L i j*v j))
    (hwf : ∀ i, w i*f i=0)
    (hzv : ∀ i, z i*v i=0)
    (hzvc : ∀ i, vc i*z i=0)
    (hzL : ∀ i, (∑ j, L i j*v j)*z i=0)
    (hvc : ∀ i, vc i*v i=(vc i)^2) :
    (∑ i, (w i)^2)-(∑ i, (z i)^2)+(∑ i, (vc i)^2)
      +(∑ i, v i*(∑ j, L i j*v j)) = 0 := by
  have h1 : (∑ i, w i*(∑ j, A i j*z j))+
      (∑ i, w i*(∑ j, A i j*v j)) = -(∑ i, (w i)^2) := by
    calc
      _ = ∑ i, w i*((∑ j, A i j*z j)+(∑ j, A i j*v j)) := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ = ∑ i, -(w i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hazv]
        calc
          _ = a*(w i*f i)-(w i)^2 := by ring
          _ = _ := by rw [hwf]; ring
      _ = _ := by rw [Finset.sum_neg_distrib]
  rw [odd_label_dot_sym A w z hsym, odd_label_dot_sym A w v hsym] at h1
  have h2 : (∑ i, (∑ j, A i j*w j)*z i) = -(∑ i, (z i)^2) := by
    calc
      _ = ∑ i, -(z i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [haw]
        calc
          _ = -(z i)^2+vc i*z i+(∑ j, L i j*v j)*z i := by ring
          _ = _ := by rw [hzvc,hzL]; ring
      _ = _ := by rw [Finset.sum_neg_distrib]
  have h3 : (∑ i, (∑ j, A i j*w j)*v i) =
      (∑ i, (vc i)^2)+(∑ i, v i*(∑ j, L i j*v j)) := by
    calc
      _ = ∑ i, ((vc i)^2+v i*(∑ j, L i j*v j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [haw]
        calc
          _ = -(z i*v i)+vc i*v i+v i*(∑ j, L i j*v j) := by ring
          _ = _ := by rw [hzv,hvc]; ring
      _ = _ := by rw [Finset.sum_add_distrib]
  rw [h2,h3] at h1
  linarith only [h1]

/-- Substitute the exact class sizes and the two signed-vector norms. -/
theorem odd_label_balanced_ledger (a e Z V VC W ell : ℤ)
    (hZ : Z+V=a*(a+1))
    (hW : W=a*(2*a+1)-1-e)
    (h : W-Z+VC+ell=0) :
    a^2-1-e+V+VC = -ell := by nlinarith only [hZ,hW,h]

/-- Positive and negative signed support counts bound the negative leave form. -/
theorem odd_label_balanced_capacity (a e V VC ell p n : ℤ)
    (h : a^2-1-e+V+VC = -ell)
    (hp : -ell ≤ 2*p*n)
    (hV : V=p+n) :
    2*(a^2-1-e+V+VC) ≤ V^2 := by
  calc
    2*(a^2-1-e+V+VC) = -2*ell := by linarith only [h]
    _ ≤ 4*p*n := by linarith only [hp]
    _ ≤ V^2 := by
      rw [hV]
      nlinarith only [sq_nonneg (p-n)]

/-- If the original high-label cut vanishes, the leave cut has exactly
    the specified quadratic crossing mass. -/
theorem odd_label_zero_original_cut (a e y V VC t ell : ℤ)
    (hV : 2*V=2*y-t) (hy : y=0) (ht : 0 ≤ t)
    (hv : 0 ≤ V) (hc : 0 ≤ VC) (hsub : VC ≤ V)
    (hcost : -ell ≤ V^2)
    (hledger : a^2-1-e+V+VC = -ell)
    (hell : V=0 → ell=0) : e=a^2-1 := by
  have hv0 : V=0 := by omega
  have hc0 : VC=0 := by omega
  rw [hv0,hc0,hell hv0] at hledger
  linarith only [hledger]

end Erdos552

#print axioms Erdos552.odd_label_balanced_propagation
#print axioms Erdos552.odd_label_dot_sym
#print axioms Erdos552.odd_label_signed_norm_ledger
#print axioms Erdos552.odd_label_balanced_ledger
#print axioms Erdos552.odd_label_balanced_capacity
#print axioms Erdos552.odd_label_zero_original_cut
