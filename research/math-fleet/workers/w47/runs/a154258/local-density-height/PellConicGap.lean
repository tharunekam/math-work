import Mathlib

namespace A154258.ConicGap

variable {K : Type*} [Field K]

private theorem split_product {x y b d w : K} (hb : b = w*w)
    (h : x^2-b*y^2=d) : (x+w*y)*(x-w*y)=d := by
  rw [hb] at h
  linear_combination h

/-- A finite field has an omitted trace of elements with a prescribed nonzero norm
in the split quadratic algebra. -/
theorem split_gap [Fintype K] (two : (2:K) ≠ 0) {b d : K}
    (hb : IsSquare b) (hd : d ≠ 0) :
    ∃ x : K, ∀ y : K, x^2-b*y^2 ≠ d := by
  classical
  rcases hb with ⟨w, hw⟩
  let f : Kˣ → K := fun u => ((u:K)+d/(u:K))/2
  have hns : ¬ Function.Surjective f := by
    intro hs
    have hle := Fintype.card_le_of_surjective f hs
    have heq := Fintype.card_eq_card_units_add_one (α := K)
    omega
  by_contra! hall
  apply hns
  intro x
  obtain ⟨y, hy⟩ := hall x
  have hp := split_product hw hy
  have hu : x+w*y ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    exact hd hp.symm
  refine ⟨Units.mk0 (x+w*y) hu, ?_⟩
  change ((x+w*y)+d/(x+w*y))/2=x
  have hdiv : d/(x+w*y)=x-w*y := (div_eq_iff hu).2 (by linear_combination -hp)
  rw [hdiv]
  apply (div_eq_iff two).2
  ring

/-- A split parameter with nonzero complementary coordinate supplies a missing
trace for every nonsquare coefficient. -/
theorem nonsplit_gap (two : (2:K) ≠ 0) {b d z : K}
    (hb : ¬ IsSquare b) (hz : z ≠ 0) (hzd : z^2 ≠ d) :
    ∃ x : K, ∀ y : K, x^2-b*y^2 ≠ d := by
  let x := (z+d/z)/2
  let v := (z-d/z)/2
  have hv : v ≠ 0 := by
    intro h
    change (z-d/z)/2=0 at h
    have h' : z-d/z=0 := (div_eq_zero_iff.mp h).resolve_right two
    have hdv : z=d/z := sub_eq_zero.mp h'
    have he := (eq_div_iff hz).1 hdv
    exact hzd (by simpa [pow_two] using he)
  have he : x^2-v^2=d := by
    dsimp [x,v]
    field_simp [two, hz]
    ring
  refine ⟨x, ?_⟩
  intro y hy
  have hs : v^2=b*y^2 := by linear_combination hy-he
  have hny : y ≠ 0 := by
    intro e
    rw [e] at hs
    simp at hs
    exact hv hs
  apply hb
  refine ⟨v/y, ?_⟩
  field_simp [hny]
  linear_combination -hs

/-- The size conditions hold in every finite prime field of characteristic ≥5. -/
theorem pell_gap [Fintype K] (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    {b d : K} (hd : d ≠ 0) : ∃ x : K, ∀ y : K, x^2-b*y^2 ≠ d := by
  classical
  by_cases hb : IsSquare b
  · exact split_gap two hb hd
  · by_cases h : (1:K)^2 = d
    · apply nonsplit_gap two hb two
      intro h'
      apply three
      linear_combination h'-h
    · exact nonsplit_gap two hb one_ne_zero h

theorem affine_gap [Fintype K] (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    {b d slope : K} (hd : d ≠ 0) (hv : slope ≠ 0) (offset : K) :
    ∃ h : K, ∀ y : K, (slope*h+offset)^2-b*y^2 ≠ d := by
  obtain ⟨x, hx⟩ := pell_gap two three (b := b) hd
  refine ⟨(x-offset)/slope, ?_⟩
  have he : slope*((x-offset)/slope)+offset=x := by
    field_simp [hv]
    ring
  rw [he]
  exact hx

end A154258.ConicGap
