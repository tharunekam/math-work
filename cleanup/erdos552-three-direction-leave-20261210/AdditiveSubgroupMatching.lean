import Mathlib

/-! Additive-subgroup signed orbit matching: algebraic certificates.
The entire graph construction is not yet formalized. -/
namespace Erdos552.AdditiveSubgroupMatching

theorem square_orbit_sum {F : Type*} [Field F] (w b : F)
    (hw : w^2-w+1=0) :
    -(b^2) - (w*b)^2 - (w^2*b)^2 = 0 := by
  calc
    _ = -(b^2) * ((w^2+w+1)*(w^2-w+1)) := by ring
    _ = 0 := by rw [hw]; ring

theorem third_mem {F : Type*} [Field F] (H : AddSubgroup F)
    (x y z : F) (h : x+y+z=0) (hx : x ∈ H) (hy : y ∈ H) :
    z ∈ H := by
  have hz : z = -(x+y) := by linear_combination h
  rw [hz]
  exact H.neg_mem (H.add_mem hx hy)

theorem pair_equation {F : Type*} [Field F] (w b : F)
    (hw : w^2-w+1=0) :
    b^2+(w*b)^2=b*(w*b) := by
  linear_combination b^2 * hw

theorem character_capacity (Q h B chi A : ℤ)
    (hB : 2*B=h-1+chi*A) :
    Q-1-2*B=Q-h-chi*A := by
  rw [hB]
  ring

theorem spectral_capacity (Q s h A K : ℝ)
    (hs : 0 < s) (hh : 0 < h)
    (hA : -s*(h-h*h/Q) ≤ h*A)
    (hQ : Q=s^2) (hK : K=Q-h-A) :
    K ≤ Q-h+s-h/s := by
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hiden : h * (-s+h/s) = -s*(h-h*h/Q) := by
    rw [hQ]
    field_simp
    <;> ring
  rw [← hiden] at hA
  have hb : -s+h/s ≤ A := by
    by_contra! hbad
    have hstrict := mul_lt_mul_of_pos_left hbad hh
    exact (not_lt_of_ge hA) hstrict
  rw [hK]
  linarith

end Erdos552.AdditiveSubgroupMatching

#print axioms Erdos552.AdditiveSubgroupMatching.square_orbit_sum
#print axioms Erdos552.AdditiveSubgroupMatching.third_mem
#print axioms Erdos552.AdditiveSubgroupMatching.pair_equation
#print axioms Erdos552.AdditiveSubgroupMatching.character_capacity
#print axioms Erdos552.AdditiveSubgroupMatching.spectral_capacity
