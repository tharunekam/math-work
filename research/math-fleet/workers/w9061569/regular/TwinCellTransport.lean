import Mathlib

namespace Erdos552

theorem twin_cell_even_matching (d a c k l : ℕ)
    (hd : d = 2*l) (ha : a ≤ 1) (hc : a = 1 → c = 0)
    (hpar : d = a+c+2*k) : a = 0 := by
  by_contra hn
  have h1 : a = 1 := by omega
  have h0 := hc h1
  omega

theorem twin_cell_exterior_capacity (d B c h : ℝ)
    (hd : 3 ≤ d) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hbig : B^2+3 ≤ d) (hsize : h ≤ B*d)
    (hpair : c*d*(d-1) ≤ h*h) : c < d-1 := by
  by_contra! hn
  have hp := mul_nonneg (show 0 ≤ c-(d-1) by linarith)
    (mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ d-1 by linarith))
  have hh2 := mul_nonneg (sub_nonneg.mpr hsize)
    (show 0 ≤ B*d+h by positivity)
  have hgap : 0 < (d-1)^2-B^2*d := by
    have h0 := mul_nonneg (show 0 ≤ d by linarith)
      (show 0 ≤ d-B^2-3 by linarith)
    nlinarith only [h0,hd]
  have hstrict := mul_pos (show 0 < d by linarith) hgap
  nlinarith only [hp,hh2,hpair,hstrict]

theorem twin_cell_small_exterior (d B h : ℝ)
    (hd : 0 ≤ d) (hbig : B+4 ≤ d) (hsize : h ≤ B*d) :
    h < (d-1)*(d-2)+1 := by
  have hp := mul_nonneg hd (show 0 ≤ d-B-4 by linarith)
  nlinarith only [hp,hsize,hd]

theorem twin_cell_pair_annihilation (d c e x : ℝ)
    (hc : 0 ≤ c) (he : e < d-1)
    (hl : c*(d-1) ≤ x) (hu : x ≤ c*e) : c = 0 := by
  by_contra hn
  have hp := mul_pos (show 0 < c by exact lt_of_le_of_ne hc (Ne.symm hn))
    (show 0 < d-1-e by linarith)
  nlinarith only [hp,hl,hu]

theorem twin_cell_unique_unmatched (d c x : ℤ)
    (hd : 2 ≤ d) (hc : 1 ≤ c)
    (hl : c*(d-1) ≤ x) (hu : x ≤ d-1) :
    c=1 ∧ x=d-1 := by
  have h1 : c=1 := by
    by_contra hn
    have hp := mul_nonneg (show 0 ≤ c-2 by omega)
      (show 0 ≤ d-1 by omega)
    nlinarith only [hp,hl,hu,hd]
  subst c
  constructor
  · rfl
  · linarith

theorem twin_cell_degree_transfer (d g p : ℤ)
    (hd : d ≤ g) (hp : 0 ≤ p)
    (h : -p = g-d-1) : (g=d ∧ p=1) ∨ (g=d+1 ∧ p=0) := by
  omega

end Erdos552

#print axioms Erdos552.twin_cell_even_matching
#print axioms Erdos552.twin_cell_exterior_capacity
#print axioms Erdos552.twin_cell_small_exterior
#print axioms Erdos552.twin_cell_pair_annihilation
#print axioms Erdos552.twin_cell_unique_unmatched
#print axioms Erdos552.twin_cell_degree_transfer
