import CubicOrder

/-! Integral norm-one points in an infinite strip of the cubic order. -/

namespace Mordell82.Cubic

private def stripPolynomial {R : Type*} [CommRing R] (j l c : R) : R :=
  8*c^3 + (9*l-66*j)*c^2 + (132*j^2-42*j*l+18*l^2)*c +
    18*j^3 + 3*j^2*l + l^3 - 1

private theorem obstructed_class (m : ℕ) [NeZero m] (j l c : ℤ)
    (obstruction : ∀ t : ZMod m, stripPolynomial (j : ZMod m) (l : ZMod m) t ≠ 0)
    (eqn : stripPolynomial j l c = 0) : False := by
  apply obstruction (c : ZMod m)
  simpa only [stripPolynomial, Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_sub,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
      congrArg (fun x : ℤ => (x : ZMod m)) eqn

private theorem strip_coefficients (j l c : ℤ) (j0 : 0 ≤ j) (j2 : j ≤ 2)
    (l0 : -1 ≤ l) (l1 : l ≤ 1) (eqn : stripPolynomial j l c = 0) :
    j = 0 ∧ l = 1 ∧ c = 0 := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hl : l = -1 ∨ l = 0 ∨ l = 1 := by omega
  rcases hj with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl
  · exact (obstructed_class 4 0 (-1) c (by decide +kernel) eqn).elim
  · exact (obstructed_class 2 0 0 c (by decide +kernel) eqn).elim
  · have product : c * (8*c^2 + 9*c + 18) = 0 := by
      unfold stripPolynomial at eqn
      linear_combination eqn
    have positive : 0 < 8*c^2 + 9*c + 18 := by nlinarith [sq_nonneg (16*c+9)]
    exact ⟨rfl,rfl,(mul_eq_zero.mp product).resolve_right (ne_of_gt positive)⟩
  · exact (obstructed_class 4 1 (-1) c (by decide +kernel) eqn).elim
  · exact (obstructed_class 2 1 0 c (by decide +kernel) eqn).elim
  · exact (obstructed_class 9 1 1 c (by decide +kernel) eqn).elim
  · exact (obstructed_class 4 2 (-1) c (by decide +kernel) eqn).elim
  · exact (obstructed_class 2 2 0 c (by decide +kernel) eqn).elim
  · exact (obstructed_class 5 2 1 c (by decide +kernel) eqn).elim

/-- The two short transverse coordinate intervals suffice, with arbitrary
signed height c. Eight residue obstructions and a positive quadratic cover
all nine pairs of transverse coordinates. -/
theorem norm_one_in_upper_strip (a b c : ℤ) (hn : norm ⟨a,b,c⟩ = 1)
    (j0 : 0 ≤ b-2*c) (j2 : b-2*c ≤ 2) (l0 : -1 ≤ a-8*c) (l1 : a-8*c ≤ 1) :
    (⟨a,b,c⟩ : Cubic) = 1 := by
  have identity : stripPolynomial (b-2*c) (a-8*c) c = norm ⟨a,b,c⟩ - 1 := by
    unfold stripPolynomial norm
    ring
  have eqn : stripPolynomial (b-2*c) (a-8*c) c = 0 := by simp only [identity,hn,sub_self]
  obtain ⟨hj,hl,hc⟩ := strip_coefficients _ _ c j0 j2 l0 l1 eqn
  have ha : a = 1 := by omega
  have hb : b = 0 := by omega
  subst a
  subst b
  subst c
  rfl

end Mordell82.Cubic

#print axioms Mordell82.Cubic.norm_one_in_upper_strip
