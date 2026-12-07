import SplitCircle

namespace Erdos132.SplitCircle

variable {K : Type*} [Field K]

def chord (z : K) : K := 2-z-z⁻¹

theorem chord_one_iff_quadratic {z : K} (hz : z ≠ 0) :
    chord z=1 ↔ z^2-z+1=0 := by
  have ident : z*(chord z-1) = -(z^2-z+1) := by
    unfold chord
    field_simp [hz] <;> ring
  constructor
  · intro h
    rw [h,sub_self,mul_zero] at ident
    exact neg_eq_zero.mp ident.symm
  · intro h
    rw [h,neg_zero] at ident
    exact sub_eq_zero.mp ((mul_eq_zero.mp ident).resolve_left hz)

theorem chord_one_order_six {z : K} (hz : z ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h : chord z=1) : orderOf z=6 := by
  have quad := (chord_one_iff_quadratic hz).mp h
  have cube : z^3= -1 := by linear_combination (z+1)*quad
  have six : z^6=1 := calc
    z^6 = (z^3)^2 := by ring
    _ = 1 := by rw [cube]; ring
  have notThree : z^3 ≠ 1 := by
    intro e
    have en : (1 : K) = -1 := e.symm.trans cube
    apply h2
    calc
      (2 : K) = 1-(-1) := by ring
      _ = 0 := sub_eq_zero.mpr en
  have notTwo : z^2 ≠ 1 := by
    intro e
    have en : z = -1 := calc
      z = z*z^2 := by rw [e,mul_one]
      _ = z^3 := by ring
      _ = -1 := cube
    rw [en] at quad
    apply h3
    calc
      (3 : K) = (-1)^2-(-1)+1 := by ring
      _ = 0 := quad
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0<6) six
  intro p hp hd
  have le := Nat.le_of_dvd (by decide : 0<6) hd
  have classify : ∀ k : Fin 7, Nat.Prime k.val → k.val ∣ 6 → k.val=2 ∨ k.val=3 := by
    decide
  rcases classify ⟨p,by omega⟩ hp hd with e | e
  · change p=2 at e
    subst p
    exact notThree
  · change p=3 at e
    subst p
    exact notTwo

theorem chord_one_of_order_six {z : K} (hz : z ≠ 0) (six : orderOf z=6) : chord z=1 := by
  apply (chord_one_iff_quadratic hz).2
  have h6 : z^6=1 := by simpa only [six] using pow_orderOf_eq_one z
  have notThree : z^3 ≠ 1 := by
    intro e
    have d : orderOf z ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr e
    rw [six] at d
    exact (by decide : ¬6∣3) d
  have notTwo : z^2 ≠ 1 := by
    intro e
    have d : orderOf z ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr e
    rw [six] at d
    exact (by decide : ¬6∣2) d
  have prod : (z^3-1)*(z^3+1)=0 := by linear_combination h6
  have cube := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr notThree)
  have split : (z+1)*(z^2-z+1)=0 := by linear_combination cube
  apply (mul_eq_zero.mp split).resolve_left
  intro e
  apply notTwo
  have hneg : z = -1 := by linear_combination e
  rw [hneg]
  ring

theorem six_dvd_of_chord_one {z : K} {t : Nat} (hz : z ≠ 0)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (eq : chord z=1) (torsion : z^t=1) : 6∣t := by
  have d : orderOf z∣t := orderOf_dvd_iff_pow_eq_one.mpr torsion
  rwa [chord_one_order_six hz h2 h3 eq] at d

#print axioms Erdos132.SplitCircle.chord_one_iff_quadratic
#print axioms Erdos132.SplitCircle.chord_one_order_six
#print axioms Erdos132.SplitCircle.chord_one_of_order_six
#print axioms Erdos132.SplitCircle.six_dvd_of_chord_one
end Erdos132.SplitCircle
