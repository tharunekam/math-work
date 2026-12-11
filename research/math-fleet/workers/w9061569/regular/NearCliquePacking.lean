import Mathlib

namespace Erdos552

open scoped BigOperators

theorem near_clique_bonferroni_point (x : ℤ) (hx : 0 ≤ x) :
    2*x ≤ 2 + x*(x-1) := by
  by_cases h : x ≤ 1
  · have h' : x = 0 ∨ x = 1 := by omega
    rcases h' with h' | h' <;> norm_num [h']
  · have hp := mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ x-2 by omega)
    nlinarith only [hp]

theorem near_clique_union_budget {ι : Type*} [Fintype ι]
    (x : ι → ℤ) (hx : ∀ i, 0 ≤ x i) (D P : ℤ)
    (hD : ∑ i, x i = D) (hP : ∑ i, x i*(x i-1) = 2*P) :
    D ≤ (Fintype.card ι : ℤ) + P := by
  classical
  have h : (∑ i, 2*x i) ≤ ∑ i, (2+x i*(x i-1)) :=
    Finset.sum_le_sum (fun i _ => near_clique_bonferroni_point (x i) (hx i))
  rw [← Finset.mul_sum, hD, Finset.sum_add_distrib, hP] at h
  simp at h
  omega

theorem near_clique_overlap (d h E q : ℤ)
    (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hprod : q*(d-q) ≤ h+2*E) (hh : h+2*E < d-1) :
    d ≤ q := by
  by_contra! hn
  have hp := mul_nonneg (show 0 ≤ q-1 by omega)
    (show 0 ≤ d-1-q by omega)
  nlinarith only [hp, hprod, hh]

theorem near_clique_degree_cap (d a h s ell : ℤ)
    (hd : 2 ≤ d) (hell : 0 ≤ ell)
    (hbound : ell ≤ d*(a+1-s)+h+s-1)
    (hmargin : h+a+1 < d) :
    s ≤ a+1 := by
  by_contra! hn
  have hp := mul_nonneg (show 0 ≤ s-a-2 by omega)
    (show 0 ≤ d-1 by omega)
  nlinarith only [hp, hell, hbound, hmargin]

theorem near_clique_membership_exclusion (d a h E C b s : ℤ)
    (ha : 0 ≤ a) (hE : 0 ≤ E) (hb : 1 ≤ b) (hs : 0 ≤ s)
    (hbs : b+s = a+2)
    (hmargin : h+(a+2)*E+C+a+1 < d)
    (hcap : b*(d+a-1-E)-C ≤ d*(a+1-s)+h+s-1) :
    False := by
  have h1 := mul_le_mul_of_nonneg_right (show b ≤ a+2 by linarith) hE
  have h2 := mul_nonneg (show 0 ≤ b by linarith) ha
  have h3 : b*d = (a+2-s)*d := by
    rw [show b = a+2-s by linarith]
  nlinarith only [hcap, hmargin, h1, h2, hbs, h3]

theorem near_clique_midband_residue (m j h t r e : ℤ)
    (hh : h = j*j+m/2+e) (ht : t = m+j)
    (hr : r = m/2+2*j*j*j+(2*j+1)*e-j*(m%2)) :
    (2*j+1)*h = j*t+r := by
  have hdiv : 2*(m/2)+m%2 = m := by omega
  have hp : j*(2*(m/2)+m%2-m) = 0 := by rw [hdiv, sub_self, mul_zero]
  rw [hh, ht, hr]
  nlinarith only [hp]

theorem near_clique_residue_deficit (t M N a R Q D : ℤ)
    (ht : 0 < t) (hR0 : 0 ≤ R) (hR : R < t)
    (hN : (a+1)*N = Q*t+R)
    (hD : D = (a+1)*N-M*t) (hD0 : 0 ≤ D) :
    R ≤ D := by
  by_cases hq : M ≤ Q
  · have hp := mul_nonneg (show 0 ≤ Q-M by linarith) ht.le
    nlinarith only [hp, hN, hD]
  · have hp := mul_nonneg (show 0 ≤ M-Q-1 by omega) ht.le
    nlinarith only [hp, hN, hD, hD0, hR]

end Erdos552

#print axioms Erdos552.near_clique_bonferroni_point
#print axioms Erdos552.near_clique_union_budget
#print axioms Erdos552.near_clique_overlap
#print axioms Erdos552.near_clique_degree_cap
#print axioms Erdos552.near_clique_membership_exclusion
#print axioms Erdos552.near_clique_midband_residue
#print axioms Erdos552.near_clique_residue_deficit
