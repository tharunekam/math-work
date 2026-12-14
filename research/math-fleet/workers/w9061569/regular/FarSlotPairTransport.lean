import Mathlib

namespace Erdos552

theorem far_transport_pair_gap (x y : ℤ) :
    (x-y)^2 / 2 ≤ x*(x-1)+y*(y-1) := by
  have h : (x-y)^2-1 ≤ 2*(x*(x-1)+y*(y-1)) := by
    nlinarith [sq_nonneg (x+y-1)]
  omega

theorem far_transport_even_sharp (q : ℤ) :
    (q-(-q))^2 / 2 = q*(q-1)+(-q)*(-q-1) := by
  have h : (q-(-q))^2 = 2*(q*(q-1)+(-q)*(-q-1)) := by ring
  rw [h]
  omega

theorem far_transport_odd_sharp (q : ℤ) :
    (q+1-(-q))^2 / 2 = (q+1)*q+(-q)*(-q-1) := by
  have h : (q+1-(-q))^2 = 2*((q+1)*q+(-q)*(-q-1))+1 := by ring
  rw [h]
  omega

theorem far_transport_sum_gap {ι : Type*} (s : Finset ι) (x y : ι → ℤ) :
    (∑ i ∈ s, (x i-y i)^2 / 2) ≤
    ∑ i ∈ s, (x i*(x i-1)+y i*(y i-1)) := by
  apply Finset.sum_le_sum
  intro i hi
  exact far_transport_pair_gap (x i) (y i)

theorem far_transport_binary_labels (p q b c : ℤ)
    (hp : p=0 ∨ p=1) (hq : q=0 ∨ q=1)
    (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) :
    (p-q+b-c)^2 / 2 =
      if (p=1 ∧ q=0 ∧ b=1 ∧ c=0) ∨
         (p=0 ∧ q=1 ∧ b=0 ∧ c=1) then 2 else 0 := by
  rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    simp [hp,hq,hb,hc] <;> norm_num

theorem far_transport_slot_cost (f d r s m k : ℤ) :
    (f^2+(2*(k-1)+1-2*(k-1)*d+2*r)*f-2*k*s+(k-1)*k*m) -
      (f^2+(2*k+1-2*k*d+2*r)*f-2*(k+1)*s+k*(k+1)*m) =
      2*((d-1)*f+s-k*m) := by ring

theorem far_transport_cut_reverse (wST wTS col imbalance : ℤ)
    (h : col+wTS-wST=imbalance) :
    wST-col = wTS-imbalance := by linarith

end Erdos552

#print axioms Erdos552.far_transport_pair_gap
#print axioms Erdos552.far_transport_even_sharp
#print axioms Erdos552.far_transport_odd_sharp
#print axioms Erdos552.far_transport_sum_gap
#print axioms Erdos552.far_transport_binary_labels
#print axioms Erdos552.far_transport_slot_cost
#print axioms Erdos552.far_transport_cut_reverse
