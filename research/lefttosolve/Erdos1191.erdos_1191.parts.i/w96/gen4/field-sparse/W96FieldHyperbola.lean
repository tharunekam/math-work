import W96FieldPairs

/-! A fixed exceptional mark cuts the regular labels out by an involution. -/

namespace W96FieldHyperbola

variable {K : Type*} [Field K] {A B X C D : K}

/-- C and D are the additive and exponential coordinates of the exceptional
mark. The two regular outputs obey the displayed symmetric equation. -/
theorem swap_equation (s : A + B = C + X) (p : A * B = D * X) :
    (A - D) * (B - D) = D * (D - C) := by
  linear_combination p - D * s

/-- Off the exceptional graph, A determines the other output. -/
theorem other_label (s : A + B = C + X) (p : A * B = D * X) (diff : A ≠ D) :
    B = D + D * (D - C) / (A - D) := by
  have nonzero := sub_ne_zero.mpr diff
  have q : B - D = D * (D - C) / (A - D) := by
    apply mul_right_cancel₀ nonzero
    exact ((mul_comm (B-D) (A-D)).trans (swap_equation s p)).trans (div_mul_cancel₀ _ nonzero).symm
  linear_combination q

theorem outputs_avoid_pole (s : A + B = C + X) (p : A * B = D * X)
    (off : D ≠ C) (nz : D ≠ 0) : A ≠ D ∧ B ≠ D := by
  have h : (A-D)*(B-D) ≠ 0 := by
    rw [swap_equation s p]
    exact mul_ne_zero nz (sub_ne_zero.mpr off)
  exact ⟨fun e => h (by rw [e, sub_self, zero_mul]), fun e => h (by rw [e, sub_self, mul_zero])⟩

/-- A second integer lift of an on-graph label cannot collide with three regular
marks. Recovering the other regular label forces equality of the two lifts. -/
theorem on_graph_single_exception {S : Set ℕ} (label : ℕ → K)
    (inj : Set.InjOn label S) {e x a b : ℕ} (off : e ∉ S) (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (s : label a + label b = label e + label x)
    (p : label a * label b = label e * label x) : a + b ≠ e + x := by
  intro eqn
  rcases W96FieldPairs.pair_of_sum_product s p with h | h
  · have same := inj hb hx h.2
    have ax : a = e := by omega
    exact off (ax ▸ ha)
  · have same := inj ha hx h.1
    have bx : b = e := by omega
    exact off (bx ▸ hb)

end W96FieldHyperbola
