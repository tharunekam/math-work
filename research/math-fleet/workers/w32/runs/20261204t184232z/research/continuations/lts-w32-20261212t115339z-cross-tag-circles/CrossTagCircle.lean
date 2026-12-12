namespace Fleet661CrossTagCircle

-- Split coordinates at an active prime: the label determines the first coordinate.
theorem split_active_label {F : Type*} [Field F] (a x y : F)
    (hxy : x*y=0) : (-x)*(a-y) = -a*x := by
  linear_combination hxy

theorem split_equal_label_lock {F : Type*} [Field F] (a x y u v : F)
    (ha : a ≠ 0) (hxy : x*y=0) (huv : u*v=0)
    (heq : (-x)*(a-y)=(-u)*(a-v)) : x=u := by
  have h : a*(x-u)=0 := by linear_combination -heq+hxy-huv
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)

theorem split_nonzero_label_lock {F : Type*} [Field F] (a x y u v : F)
    (ha : a ≠ 0) (hxy : x*y=0) (huv : u*v=0)
    (heq : (-x)*(a-y)=(-u)*(a-v)) (hn : (-x)*(a-y) ≠ 0) :
    x=u ∧ y=0 ∧ v=0 := by
  have hxu := split_equal_label_lock a x y u v ha hxy huv heq
  have hx : x ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hu : u ≠ 0 := fun hz => hx (hxu.trans hz)
  exact ⟨hxu, (mul_eq_zero.mp hxy).resolve_left hx,
    (mul_eq_zero.mp huv).resolve_left hu⟩

theorem split_zero_label_lock {F : Type*} [Field F] (a x y : F)
    (ha : a ≠ 0) (hxy : x*y=0) (heq : (-x)*(a-y)=0) : x=0 := by
  have h : a*x=0 := by linear_combination -heq+hxy
  exact (mul_eq_zero.mp h).resolve_left ha

-- The actual chord is at most twice the attained radius.
theorem equal_label_chord_bound {X : Type*} [MetricSpace X]
    (a b c : X) (h : dist a b = dist a c) :
    dist b c ≤ 2 * dist a b := by
  calc
    dist b c ≤ dist b a + dist a c := dist_triangle b a c
    _ = 2 * dist a b := by rw [dist_comm b a, ← h]; ring

theorem local_radius_singleton {X : Type*} [MetricSpace X]
    (a b c : X) (P : ℝ) (h : dist a b = dist a c)
    (hsep : b ≠ c → P ≤ (dist b c)^2)
    (hP : 4*(dist a b)^2 < P) : b=c := by
  by_contra hne
  have hc := equal_label_chord_bound a b c h
  have hsq : 0 ≤ (2*dist a b-dist b c)*(2*dist a b+dist b c) :=
    mul_nonneg (sub_nonneg.mpr hc) (by positivity)
  nlinarith [hsep hne, hsq]

-- Dividing the equal-norm secant identity by its nonzero mismatch product.
theorem secant_norm_expansion (D x y u v : ℤ) :
    (u-D*x)^2+(v-D*y)^2-(u^2+v^2) =
      D*(D*(x^2+y^2)-2*(u*x+v*y)) := by ring

theorem secant_norm_cancel (D x y u v : ℤ) (hD : D ≠ 0)
    (heq : (u-D*x)^2+(v-D*y)^2=u^2+v^2) :
    D*(x^2+y^2)=2*(u*x+v*y) := by
  have h : D*(D*(x^2+y^2)-2*(u*x+v*y))=0 := by
    rw [← secant_norm_expansion, heq, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD)

theorem cross_tag_det_scale (P D x y u v : ℤ)
    (h : D ∣ x*v-y*u) : P*D*D ∣ P*D*(x*v-y*u) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, by rw [hk]; ring⟩

-- Numerator pair sum in the sparse reciprocal construction.
theorem reciprocal_label_sum (P T z : ℤ) :
    (P+T+2*z)+(P+T-2*z)=2*(P+T) := by ring

end Fleet661CrossTagCircle
