import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Colour-resolved kernel identity for the signed completion defect. -/
theorem odd_colour_defect_kernel {M C : Type*} [Fintype M] [Fintype C]
    (R : M → C → ℤ) (L : C → C → ℤ) (tm : M → ℤ) (tc : C → ℤ) (a : ℤ)
    (hR : ∀ b, (∑ j, R b j*tc j)=a-tm b)
    (hcol : ∀ i, (∑ b, R b i)=2)
    (hL : ∀ i, (∑ j, L i j*tc j)=2*a-2*tc i-(∑ b, R b i*tm b))
    (i : C) :
    (∑ b, R b i*(∑ j, R b j*tc j))-2*tc i-(∑ j, L i j*tc j)=0 := by
  simp_rw [hR]
  have heq : (∑ b, R b i*(a-tm b)) =
      a*(∑ b, R b i)-(∑ b, R b i*tm b) := by
    calc
      _ = ∑ b, (a*R b i-R b i*tm b) := by
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [heq,hcol i,hL i]
  ring

/-- Unbalanced signed propagation retaining the constant-vector term. -/
theorem odd_unbalanced_propagation {ι : Type*} [Fintype ι]
    (A L : ι → ι → ℤ) (f z v vc w g : ι → ℤ) (a ell : ℤ)
    (hf : ∀ i, (∑ j, A i j*f j)=2*(z i+v i))
    (hzv : ∀ i, (∑ j, A i j*(z j+v j))=a*f i-w i-ell)
    (hg : ∀ i, (∑ j, A i j)=g i)
    (hgram : ∀ i, (∑ j, A i j*(∑ k, A j k*(z k+v k))) =
      (2*a+1)*z i+2*a*v i-vc i-(∑ j, L i j*v j)-(2*a+1)*ell)
    (i : ι) :
    (∑ j, A i j*w j) = -z i+vc i+(∑ j, L i j*v j)-ell*(g i-(2*a+1)) := by
  have h := hgram i
  simp_rw [hzv] at h
  have heq : (∑ j, A i j*(a*f j-w j-ell)) =
      a*(∑ j, A i j*f j)-(∑ j, A i j*w j)-ell*(∑ j, A i j) := by
    calc
      _ = ∑ j, (a*(A i j*f j)-A i j*w j-ell*A i j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [heq,hf i,hg i] at h
  nlinarith only [h]

/-- Symmetry transfers a finite adjacency operator between signed vectors. -/
private theorem odd_unbalanced_dot_sym {ι : Type*} [Fintype ι]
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


/-- Symmetry and the two unbalanced propagation equations give the exact norm ledger. -/
theorem odd_unbalanced_norm_ledger {ι : Type*} [Fintype ι]
    (A L : ι → ι → ℤ) (f z v vc w x : ι → ℤ) (a ell : ℤ)
    (hsym : ∀ i j, A i j=A j i)
    (hazv : ∀ i, (∑ j, A i j*z j)+(∑ j, A i j*v j)=a*f i-w i-ell)
    (haw : ∀ i, (∑ j, A i j*w j) = -z i+vc i+(∑ j, L i j*v j)-ell*x i)
    (hwf : ∀ i, w i*f i=0)
    (hzv : ∀ i, z i*v i=0)
    (hzvc : ∀ i, vc i*z i=0)
    (hzL : ∀ i, (∑ j, L i j*v j)*z i=0)
    (hvc : ∀ i, vc i*v i=(vc i)^2)
    (hxz : ∀ i, x i*z i=z i)
    (hxv : ∀ i, x i*v i= -vc i)
    (hsum : (∑ i, z i)-(∑ i, vc i)-(∑ i, w i)=2*(a-1)*ell) :
    (∑ i, (w i)^2)-(∑ i, (z i)^2)+(∑ i, (vc i)^2)
      +(∑ i, v i*(∑ j, L i j*v j)) = 2*(a-1)*ell^2 := by
  have h1 : (∑ i, w i*(∑ j, A i j*z j))+
      (∑ i, w i*(∑ j, A i j*v j)) =
      -(∑ i, (w i)^2)-ell*(∑ i, w i) := by
    calc
      _ = ∑ i, w i*((∑ j, A i j*z j)+(∑ j, A i j*v j)) := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ = ∑ i, (-(w i)^2-ell*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hazv]
        calc
          _ = a*(w i*f i)-(w i)^2-ell*w i := by ring
          _ = _ := by rw [hwf]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [odd_unbalanced_dot_sym A w z hsym, odd_unbalanced_dot_sym A w v hsym] at h1
  have h2 : (∑ i, (∑ j, A i j*w j)*z i) =
      -(∑ i, (z i)^2)-ell*(∑ i, z i) := by
    calc
      _ = ∑ i, (-(z i)^2-ell*z i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [haw]
        calc
          _ = -(z i)^2+vc i*z i+(∑ j, L i j*v j)*z i-ell*(x i*z i) := by ring
          _ = _ := by rw [hzvc,hzL,hxz]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  have h3 : (∑ i, (∑ j, A i j*w j)*v i) =
      (∑ i, (vc i)^2)+(∑ i, v i*(∑ j, L i j*v j))+ell*(∑ i, vc i) := by
    calc
      _ = ∑ i, ((vc i)^2+v i*(∑ j, L i j*v j)+ell*vc i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [haw]
        calc
          _ = -(z i*v i)+vc i*v i+v i*(∑ j, L i j*v j)-ell*(x i*v i) := by ring
          _ = _ := by rw [hzv,hvc,hxv]; ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [h2,h3] at h1
  have h4 := congrArg (fun t : ℤ => ell*t) hsum
  nlinarith only [h1,h4]

/-- Exact norm substitution for the unbalanced cut. -/
theorem odd_unbalanced_cut_ledger (a e Z V VC W cost ell : ℤ)
    (hZ : Z+V=a*(a+1)+ell^2)
    (hW : W=a*(2*a+1)-1-e)
    (h : W-Z+VC+cost=2*(a-1)*ell^2) :
    a^2-1-e+V+VC-(2*a-1)*ell^2 = -cost := by
  nlinarith only [hZ,hW,h]

/-- Signed capacity retains the imbalance in the positive and negative counts. -/
theorem odd_unbalanced_signed_capacity (a e V VC cost ell p n S : ℤ)
    (h : a^2-1-e+V+VC-(2*a-1)*ell^2 = -cost)
    (hp : -cost ≤ 2*p*n)
    (hV : V=p+n) (hS : S=p-n) :
    2*(a^2-1-e+V+VC-(2*a-1)*ell^2) ≤ V^2-S^2 := by
  rw [h,hV,hS]
  nlinarith only [hp]

/-- Small minority support bounds the signed capacity. -/
theorem odd_unbalanced_minority_budget (e V S cost : ℤ)
    (hs : 0 ≤ S) (hsv : S ≤ V)
    (hd : V-S ≤ e^2) (hc : 2*cost ≤ V^2-S^2) :
    cost ≤ e^2*V := by
  have h1 := mul_nonneg (show 0 ≤ e^2-(V-S) by linarith) (show 0 ≤ V+S by linarith)
  have h2 := mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hsv)
  nlinarith only [h1,h2,hc]

/-- Off-balanced boundary forces the exact polynomial budget. -/
theorem odd_unbalanced_boundary_budget (a e V VC : ℤ)
    (he : 2 ≤ e) (hvc : 0 ≤ VC)
    (hV : V ≤ (a+1)*e+e^2)
    (hcap : a^2-1-e+V+VC-(2*a-1)*e^2 ≤ e^2*V) :
    a^2 ≤ (e^3+2*e^2-e)*a+e^4+e^3-2*e^2+1 := by
  have he2 := mul_nonneg (show 0 ≤ e-2 by linarith) (show 0 ≤ e+2 by linarith)
  have h1 := mul_nonneg (show 0 ≤ e^2-1 by nlinarith only [he2])
    (sub_nonneg.mpr hV)
  nlinarith only [h1,hcap,hvc]

/-- The polynomial budget fails past the cubic threshold. -/
theorem odd_unbalanced_boundary_excluded (a e : ℤ)
    (he : 2 ≤ e) (ha : e^3+2*e^2 ≤ a)
    (h : a^2 ≤ (e^3+2*e^2-e)*a+e^4+e^3-2*e^2+1) : False := by
  have h0 := mul_nonneg (show 0 ≤ e-2 by linarith) (sq_nonneg e)
  have h1 := mul_nonneg (show 0 ≤ e-2 by linarith) (show 0 ≤ e+2 by linarith)
  have ha0 : 0 ≤ a := by nlinarith only [ha,h0,h1]
  have h2 := mul_nonneg ha0 (sub_nonneg.mpr ha)
  have h3 := mul_nonneg (show 0 ≤ e by linarith) (sub_nonneg.mpr ha)
  nlinarith only [h,h0,h1,h2,h3]

/-- The sharper exact two-edge threshold. -/
theorem odd_unbalanced_two_cut_excluded (a : ℤ)
    (ha : 16 ≤ a) (h : a^2 ≤ 14*a+17) : False := by
  have h1 := mul_nonneg (show 0 ≤ a-16 by linarith) (show 0 ≤ a+2 by linarith)
  nlinarith only [h,h1]

/-- The surviving almost-balanced two-edge cut forces a middle colour budget. -/
theorem odd_unbalanced_middle_budget (a V VC S t : ℤ)
    (ha : 6 ≤ a) (ht : 0 ≤ t) (htop : t ≤ 2*a+2)
    (hv : 0 ≤ V) (hvc : 0 ≤ VC)
    (hl : 4*a-2-t ≤ 2*V) (hu : 2*V ≤ 4*a+6-t)
    (hs : 2*a+2-t ≤ 2*S)
    (hcap : 2*(a^2-2*a-2+V+VC) ≤ V^2-S^2) :
    t ≤ a+9 := by
  have h1 := mul_nonneg (show 0 ≤ 4*a+6-t-2*V by omega)
    (show 0 ≤ 4*a+6-t+2*V by omega)
  have h2 := mul_nonneg (show 0 ≤ 2*S-(2*a+2-t) by omega)
    (show 0 ≤ 2*S+(2*a+2-t) by omega)
  have hb : (a+1)*t ≤ a^2+10*a+14 := by
    nlinarith only [h1,h2,hcap,hl,hvc]
  by_contra hn
  have hn1 : a+10 ≤ t := by omega
  have h3 := mul_nonneg (show 0 ≤ a+1 by omega) (sub_nonneg.mpr hn1)
  nlinarith only [hb,h3,ha]

end Erdos552

#print axioms Erdos552.odd_colour_defect_kernel
#print axioms Erdos552.odd_unbalanced_propagation
#print axioms Erdos552.odd_unbalanced_norm_ledger
#print axioms Erdos552.odd_unbalanced_cut_ledger
#print axioms Erdos552.odd_unbalanced_signed_capacity
#print axioms Erdos552.odd_unbalanced_minority_budget
#print axioms Erdos552.odd_unbalanced_boundary_budget
#print axioms Erdos552.odd_unbalanced_boundary_excluded
#print axioms Erdos552.odd_unbalanced_two_cut_excluded
#print axioms Erdos552.odd_unbalanced_middle_budget
