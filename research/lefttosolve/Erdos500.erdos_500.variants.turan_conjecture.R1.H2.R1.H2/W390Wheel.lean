import W390SplitLink

/-! The wheel on a five-cycle cannot occur as a clean link. -/

namespace W390Wheel

open W390SplitLink

/-- Pivot 0, rim vertices 1 through 5, and hub 6. -/
def WheelTrace (e : Faces) : Prop :=
  ∀ i j : Fin 7, 0 < i → i < j →
    (e 0 i j : ℕ) =
      if j = 6 ∨ j.val = i.val + 1 ∨ (i = 1 ∧ j = 5) then 1 else 0

set_option maxHeartbeats 1000000 in
theorem impossible (e : Faces) (hc : LocallyClean e) (hw : WheelTrace e) : False := by
  have t12 := hw 1 2 (by decide) (by decide)
  have t13 := hw 1 3 (by decide) (by decide)
  have t14 := hw 1 4 (by decide) (by decide)
  have t15 := hw 1 5 (by decide) (by decide)
  have t16 := hw 1 6 (by decide) (by decide)
  have t23 := hw 2 3 (by decide) (by decide)
  have t24 := hw 2 4 (by decide) (by decide)
  have t25 := hw 2 5 (by decide) (by decide)
  have t26 := hw 2 6 (by decide) (by decide)
  have t34 := hw 3 4 (by decide) (by decide)
  have t35 := hw 3 5 (by decide) (by decide)
  have t36 := hw 3 6 (by decide) (by decide)
  have t45 := hw 4 5 (by decide) (by decide)
  have t46 := hw 4 6 (by decide) (by decide)
  have t56 := hw 5 6 (by decide) (by decide)
  norm_num at t12 t13 t14 t15 t16 t23 t24 t25 t26 t34 t35 t36 t45 t46 t56

  have zero (i j k : Fin 7) (h : Legal (3 + (e i j k : ℕ))) :
      (e i j k : ℕ) = 0 := by
    have h4 := h.2
    have bound := (e i j k).isLt
    omega
  have one (i j k : Fin 7) (h : Legal (1 + (e i j k : ℕ))) :
      (e i j k : ℕ) = 1 := by
    have h1 := h.1
    have bound := (e i j k).isLt
    omega

  have z12 : (e 1 2 6 : ℕ) = 0 := zero 1 2 6 (by
    simpa [sumFour, t12, t16, t26] using hc 0 1 2 6 (by decide) (by decide) (by decide))
  have z23 : (e 2 3 6 : ℕ) = 0 := zero 2 3 6 (by
    simpa [sumFour, t23, t26, t36] using hc 0 2 3 6 (by decide) (by decide) (by decide))
  have z34 : (e 3 4 6 : ℕ) = 0 := zero 3 4 6 (by
    simpa [sumFour, t34, t36, t46] using hc 0 3 4 6 (by decide) (by decide) (by decide))
  have z45 : (e 4 5 6 : ℕ) = 0 := zero 4 5 6 (by
    simpa [sumFour, t45, t46, t56] using hc 0 4 5 6 (by decide) (by decide) (by decide))
  have z15 : (e 1 5 6 : ℕ) = 0 := zero 1 5 6 (by
    simpa [sumFour, t15, t16, t56] using hc 0 1 5 6 (by decide) (by decide) (by decide))
  have o124 : (e 1 2 4 : ℕ) = 1 := one 1 2 4 (by
    simpa [sumFour, t12, t14, t24] using hc 0 1 2 4 (by decide) (by decide) (by decide))
  have o134 : (e 1 3 4 : ℕ) = 1 := one 1 3 4 (by
    simpa [sumFour, t13, t14, t34] using hc 0 1 3 4 (by decide) (by decide) (by decide))
  have o135 : (e 1 3 5 : ℕ) = 1 := one 1 3 5 (by
    simpa [sumFour, t13, t15, t35] using hc 0 1 3 5 (by decide) (by decide) (by decide))
  have o235 : (e 2 3 5 : ℕ) = 1 := one 2 3 5 (by
    simpa [sumFour, t23, t25, t35] using hc 0 2 3 5 (by decide) (by decide) (by decide))
  have o245 : (e 2 4 5 : ℕ) = 1 := one 2 4 5 (by
    simpa [sumFour, t24, t25, t45] using hc 0 2 4 5 (by decide) (by decide) (by decide))

  have equal_bits (a b : Fin 2) (h : Legal ((a : ℕ) + b)) : (a : ℕ) = b := by
    have h1 := h.1
    have ha := a.isLt
    have hb := b.isLt
    omega
  have y1 : (e 1 2 3 : ℕ) = e 1 3 6 := equal_bits _ _ (by
    simpa [sumFour, z12, z23] using hc 1 2 3 6 (by decide) (by decide) (by decide))
  have y2 : (e 2 3 4 : ℕ) = e 2 4 6 := equal_bits _ _ (by
    simpa [sumFour, z23, z34] using hc 2 3 4 6 (by decide) (by decide) (by decide))
  have y3 : (e 3 4 5 : ℕ) = e 3 5 6 := equal_bits _ _ (by
    simpa [sumFour, z34, z45] using hc 3 4 5 6 (by decide) (by decide) (by decide))
  have y4 : (e 1 4 5 : ℕ) = e 1 4 6 := equal_bits _ _ (by
    simpa [sumFour, z15, z45] using hc 1 4 5 6 (by decide) (by decide) (by decide))
  have y5 : (e 1 2 5 : ℕ) = e 2 5 6 := equal_bits _ _ (by
    simpa [sumFour, z12, z15] using hc 1 2 5 6 (by decide) (by decide) (by decide))

  have u1 := hc 1 2 3 4 (by decide) (by decide) (by decide)
  have u2 := hc 2 3 4 5 (by decide) (by decide) (by decide)
  have u3 := hc 1 3 4 5 (by decide) (by decide) (by decide)
  have u4 := hc 1 2 4 5 (by decide) (by decide) (by decide)
  have u5 := hc 1 2 3 5 (by decide) (by decide) (by decide)
  have l1 := hc 1 2 4 6 (by decide) (by decide) (by decide)
  have l2 := hc 1 3 4 6 (by decide) (by decide) (by decide)
  have l3 := hc 1 3 5 6 (by decide) (by decide) (by decide)
  have l4 := hc 2 3 5 6 (by decide) (by decide) (by decide)
  have l5 := hc 2 4 5 6 (by decide) (by decide) (by decide)
  simp only [sumFour, Legal, z12, z23, z34, z45, z15, o124, o134, o135, o235, o245,
    y1, y2, y3, y4, y5] at u1 u2 u3 u4 u5 l1 l2 l3 l4 l5
  have b1 := (e 1 3 6).isLt
  have b2 := (e 2 4 6).isLt
  have b3 := (e 3 5 6).isLt
  have b4 := (e 1 4 6).isLt
  have b5 := (e 2 5 6).isLt
  omega

end W390Wheel
