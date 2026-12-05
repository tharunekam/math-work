
namespace Fleet661

/-- A pin with fewer than half as many squared values as points has a
three-element equal-value fiber. -/
theorem exists_three_in_image_fiber_of_two_mul_card_lt
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β)
    (h : 2 * (S.image f).card < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f a = f b ∧ f a = f c := by
  by_contra hnone
  have hbound : S.card ≤ 2 * (S.image f).card := by
    refine Finset.card_le_mul_card_image S 2 ?_
    intro r hr
    obtain ⟨a, ha, har⟩ := Finset.mem_image.mp hr
    by_cases hex : ∃ b ∈ S.filter (fun z => f z = r), b ≠ a
    · obtain ⟨b, hb, hba⟩ := hex
      have hbs := (Finset.mem_filter.mp hb).1
      have hbr := (Finset.mem_filter.mp hb).2
      have hsub : S.filter (fun z => f z = r) ⊆ ({a,b} : Finset α) := by
        intro c hc
        by_cases hca : c = a
        · simp [hca]
        by_cases hcb : c = b
        · simp [hcb]
        exact False.elim (hnone ⟨a, ha, b, hbs, c, (Finset.mem_filter.mp hc).1,
          hba.symm, hca.symm, hcb.symm, har.trans hbr.symm,
          har.trans (Finset.mem_filter.mp hc).2.symm⟩)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : S.filter (fun z => f z = r) ⊆ ({a} : Finset α) := by
        intro c hc
        simp only [Finset.mem_singleton]
        by_contra hca
        exact hex ⟨c,hc,hca⟩
      exact (Finset.card_le_card hsub).trans (by simp)
  exact (not_lt_of_ge hbound) h

/-- Nonzero differences from a common point on a circle cannot be parallel
unless their endpoints coincide. -/
theorem circle_three_differences_det_ne
    (u v s t x y : ℝ)
    (hu : u^2+v^2 = 2*(x*u+y*v))
    (hs : s^2+t^2 = 2*(x*s+y*t))
    (hU : 0 < u^2+v^2) (hV : 0 < s^2+t^2)
    (hUV : 0 < (u-s)^2+(v-t)^2) :
    u*t-v*s ≠ 0 := by
  intro hd
  have hx : (u^2+v^2)*s = (s^2+t^2)*u := by
    linear_combination s*hu-u*hs-2*y*hd
  have hy : (u^2+v^2)*t = (s^2+t^2)*v := by
    linear_combination t*hu-v*hs+2*x*hd
  have h1 : (u^2+v^2)*(u*s+v*t-(s^2+t^2)) = 0 := by
    linear_combination u*hx+v*hy
  have h2 : (s^2+t^2)*(u*s+v*t-(u^2+v^2)) = 0 := by
    linear_combination -s*hx-t*hy
  have h1' := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hU)
  have h2' := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hV)
  nlinarith only [h1', h2', hUV]

theorem real_pair_delta_square_pos (a b : ℝ × ℝ) (h : a ≠ b) :
    0 < (b.1-a.1)^2+(b.2-a.2)^2 := by
  by_cases hx : b.1 = a.1
  · have hy : b.2 ≠ a.2 := by
      intro he
      exact h (Prod.ext hx.symm he.symm)
    have hp : 0 < (b.2-a.2)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
    nlinarith only [hp, sq_nonneg (b.1-a.1)]
  · have hp : 0 < (b.1-a.1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
    nlinarith only [hp, sq_nonneg (b.2-a.2)]

/-- This is the geometry needed for a fixed-color search over all real pins,
not only pins in a prescribed lattice or spectrum. -/
theorem fixed_real_color_small_pin_noncollinear_triple
    (A : Finset (ℝ × ℝ)) (x y : ℝ)
    (h : 2*(A.image (fun a => (a.1-x)^2+(a.2-y)^2)).card < A.card) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      (a.1-x)^2+(a.2-y)^2 = (b.1-x)^2+(b.2-y)^2 ∧
      (a.1-x)^2+(a.2-y)^2 = (c.1-x)^2+(c.2-y)^2 ∧
      (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) ≠ 0 := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hd1,hd2⟩ :=
    exists_three_in_image_fiber_of_two_mul_card_lt A
      (fun a => (a.1-x)^2+(a.2-y)^2) h
  refine ⟨a,ha,b,hb,c,hc,hd1,hd2,?_⟩
  apply circle_three_differences_det_ne
    (b.1-a.1) (b.2-a.2) (c.1-a.1) (c.2-a.2) (x-a.1) (y-a.2)
  · linear_combination -hd1
  · linear_combination -hd2
  · exact real_pair_delta_square_pos a b hab
  · exact real_pair_delta_square_pos a c hac
  · have hp := real_pair_delta_square_pos b c hbc
    nlinarith only [hp]

/-- Exact Cramer numerators, without division or an assumption on a
computational representation of the center. -/
theorem circle_three_center_cramer
    (u v s t x y : ℝ)
    (hu : u^2+v^2 = 2*(x*u+y*v))
    (hs : s^2+t^2 = 2*(x*s+y*t)) :
    2*(u*t-v*s)*x = (u^2+v^2)*t-v*(s^2+t^2) ∧
    2*(u*t-v*s)*y = u*(s^2+t^2)-(u^2+v^2)*s := by
  constructor
  · linear_combination -t*hu+v*hs
  · linear_combination s*hu-u*hs

/-- Different local occupancy baselines are allowed for the two colors. -/
theorem collision_occupancy_two_baselines
    {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (ca cb : ℝ)
    (ha : ca ≤ ∑ i ∈ S, (a i)^2)
    (hb : cb ≤ ∑ i ∈ S, (b i)^2) :
    2*max 0 ((∑ i ∈ S, a i*b i)-(ca+cb)/2) ≤
      (∑ i ∈ S, (a i)^2)+(∑ i ∈ S, (b i)^2)-ca-cb := by
  have hs : 0 ≤ ∑ i ∈ S, (a i-b i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (a i-b i))
  rw [collision_occupancy_square_identity] at hs
  by_cases h : 0 ≤ (∑ i ∈ S, a i*b i)-(ca+cb)/2
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left (le_of_not_ge h)]
    linarith

end Fleet661
