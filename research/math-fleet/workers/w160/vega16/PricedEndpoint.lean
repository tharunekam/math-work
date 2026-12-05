import CheapWing
import Vega16Band

namespace W160CheapWing

open W160VegaRounding

/-- A finite, linear certificate once I, D, j and the prices are fixed.
Saturate I and D, then place the residual on j. -/
theorem sparse_mask_of_priced_endpoint (I D : Finset V) (j : V) (w price : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hj : j ∉ D) (hdisj : Disjoint I (insert j D))
    (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y)
    (hb : ∀ x ∈ insert j D, ∀ y ∈ insert j D, ¬ adj x y)
    (r : ℝ) (hr : (∑ x, onSet I w x) + (∑ x, onSet D w x) + r = 1/2)
    (hcap : 0 ≤ r ∧ r ≤ w j)
    (hp : ∀ x ∈ insert j D, degreeTo I w x ≤ price x)
    (hbudget : 2*((∑ x, price x * onSet D w x) + price j*r) ≤ 1/25) :
    ∃ (K : Finset V) (k : V), k ∉ K ∧
      (∑ x ∈ K, w x) ≤ 1/2 ∧ 1/2 - (∑ x ∈ K, w x) ≤ w k ∧
      25 * energy (choose w K k) ≤ 1 := by
  let g : V → ℝ := fun x => onSet D w x + (if x=j then r else 0)
  apply sparse_mask_of_priced_wing I (insert j D) w g price hw hdisj hi hb
  · intro x
    by_cases he : x=j
    · subst x
      simpa [g,onSet,hj] using hcap
    · by_cases hx : x ∈ D
      · simp [g,onSet,he,hx,hw x]
      · simp [g,onSet,he,hx,hw x]
  · intro x hx
    have he : x ≠ j := by
      intro e
      subst x
      exact hx (Finset.mem_insert_self j D)
    have hd : x ∉ D := fun h => hx (Finset.mem_insert_of_mem h)
    simp [g,onSet,he,hd]
  · have hsum : (∑ x, g x) = (∑ x, onSet D w x) + r := by
      simp [g,Finset.sum_add_distrib]
    rw [hsum]
    linarith only [hr]
  · exact hp
  · simpa [g,mul_add,mul_ite,Finset.sum_add_distrib] using hbudget

private def A : Finset V := {L 3,L 4,L 5,R 0,R 2,R 7}
private def D : Finset V := {L 2,R 5}
private noncomputable def price (x : V) : ℝ :=
  if x=L 2 then 1/10 else if x=R 5 then 1/50 else 1/5

/-- A nonempty region outside the uniform-price certificate. The endpoint has
three differently priced neighbors. -/
theorem escape_cell (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (r : ℝ)
    (hm : w (L 3)+w (L 4)+w (L 5)+w (R 0)+w (R 2)+w (R 7)+
          w (L 2)+w (R 5)+r=1/2)
    (hr : 0 ≤ r ∧ r ≤ w (L 1))
    (h2 : w (L 5)+w (R 0) ≤ 1/10)
    (h5 : w (R 0)+w (R 7) ≤ 1/50)
    (h1 : w (L 4)+w (L 5)+w (R 0) ≤ 1/5)
    (hb : 2*(w (L 2)/10+w (R 5)/50+r/5) ≤ 1/25) :
    ∃ (K : Finset V) (k : V), k ∉ K ∧
      (∑ x ∈ K, w x) ≤ 1/2 ∧ 1/2 - (∑ x ∈ K, w x) ≤ w k ∧
      25 * energy (choose w K k) ≤ 1 := by
  apply sparse_mask_of_priced_endpoint A D (L 1) w price hw (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r
  · simp only [sum_V]
    norm_num [A,D,onSet,L,R,Fin.ext_iff] <;> linarith only [hm]
  · exact hr
  · intro x hx
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [degreeTo,sum_V] <;>
      norm_num [A,onSet,price,adj,L,R,Fin.ext_iff] <;> linarith only [h1,h2,h5]
  · simp only [sum_V]
    norm_num [D,onSet,price,L,R,Fin.ext_iff] <;> linarith only [hb]

end W160CheapWing
