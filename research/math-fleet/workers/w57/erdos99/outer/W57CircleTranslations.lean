import Mathlib

namespace W57.CircleTranslations

open ComplexConjugate

private theorem norm_product_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    z * conj z = w * conj w := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]

private theorem translated_norm_identity {z t : ℂ} (h : ‖z + t‖ = ‖z‖) :
    t * conj z = -(z + t) * conj t := by
  have he := norm_product_eq h
  rw [map_add] at he
  linear_combination he

/-- On a common circle, the second possible starting point of a fixed
nonzero displacement is the negative of the first endpoint. -/
theorem start_eq_or_neg_end {x u t : ℂ} (ht : t ≠ 0)
    (hx : ‖x + t‖ = ‖x‖) (hu : ‖u + t‖ = ‖u‖) (hs : ‖x‖ = ‖u‖) :
    u = x ∨ u = -(x + t) := by
  have hxq := translated_norm_identity hx
  have huq := translated_norm_identity hu
  have hnorm := norm_product_eq hs
  have hfact : (x-u) * (x+u+t) * conj t = 0 := by
    linear_combination x * hxq - u * huq - t * hnorm
  have hconj : conj t ≠ 0 := by
    intro he
    apply ht
    simpa using congrArg (fun a : ℂ => conj a) he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hconj) with h | h
  · exact Or.inl (sub_eq_zero.mp h).symm
  · right
    linear_combination h

/-- Two ordered circle chords with the same nonzero displacement either coincide
or are each other's reversed antipodal chord. -/
theorem chords_eq_or_antipodal {x y u v t : ℂ} {D : ℝ} (ht : t ≠ 0)
    (hx : ‖x‖ = D) (hy : ‖y‖ = D) (hu : ‖u‖ = D) (hv : ‖v‖ = D)
    (hxy : y - x = t) (huv : v - u = t) :
    (u,v) = (x,y) ∨ (u,v) = (-y,-x) := by
  have hy' : y = x + t := by linear_combination hxy
  have hv' : v = u + t := by linear_combination huv
  have hs := start_eq_or_neg_end (x := x) (u := u) ht (by rw [← hy', hy, hx])
    (by rw [← hv', hv, hu]) (hx.trans hu.symm)
  rcases hs with he | he
  · left
    apply Prod.ext he
    rw [hv', hy', he]
  · right
    apply Prod.ext
    · rw [hy']
      exact he
    · rw [hv', he]
      ring

/-- Ordered point pairs with exactly the indicated oriented displacement. -/
noncomputable def fiber (S : Finset ℂ) (t : ℂ) : Finset (ℂ × ℂ) :=
  (S ×ˢ S).filter (fun p => p.2 - p.1 = t)

/-- Each nonzero displacement occurs at most twice among the ordered chords. -/
theorem fiber_card_le_two (S : Finset ℂ) {D : ℝ} (hnorm : ∀ z ∈ S, ‖z‖ = D)
    {t : ℂ} (ht : t ≠ 0) : (fiber S t).card ≤ 2 := by
  classical
  by_cases hnon : (fiber S t).Nonempty
  · obtain ⟨p,hp⟩ := hnon
    obtain ⟨hpS,hpt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hpS
    have hsub : fiber S t ⊆ {p, (-p.2, -p.1)} := by
      intro q hq
      obtain ⟨hqS,hqt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hqS
      have he := chords_eq_or_antipodal ht (hnorm _ hp₁) (hnorm _ hp₂)
        (hnorm _ hq₁) (hnorm _ hq₂) hpt hqt
      change q = p ∨ q = (-p.2, -p.1) at he
      simpa only [Finset.mem_insert, Finset.mem_singleton] using he
    calc
      (fiber S t).card ≤ ({p,(-p.2,-p.1)} : Finset (ℂ × ℂ)).card := Finset.card_le_card hsub
      _ ≤ ({(-p.2,-p.1)} : Finset (ℂ × ℂ)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnon]
    norm_num

/-- All ordered chords with a nonzero displacement in a finite alphabet. -/
noncomputable def stepPairs (S H : Finset ℂ) : Finset (ℂ × ℂ) :=
  (S ×ˢ S).filter (fun p => p.2 - p.1 ≠ 0 ∧ p.2 - p.1 ∈ H)

/-- The alphabet may contain zero. Only pairs of different sites are counted. -/
theorem stepPairs_card_le (S H : Finset ℂ) {D : ℝ} (hnorm : ∀ z ∈ S, ‖z‖ = D) :
    (stepPairs S H).card ≤ 2 * H.card := by
  classical
  by_contra! h
  let d (p : ℂ × ℂ) := p.2 - p.1
  have hmap (p) (hp : p ∈ stepPairs S H) : d p ∈ H := (Finset.mem_filter.mp hp).2.2
  have h' : H.card * 2 < (stepPairs S H).card := by omega
  obtain ⟨t, _, hmany⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := stepPairs S H) (t := H) (f := d) hmap h'
  obtain ⟨p,hp,_,_,_,_,_,_,_⟩ := Finset.two_lt_card.mp hmany
  obtain ⟨hpS,hpt⟩ := Finset.mem_filter.mp hp
  have ht : t ≠ 0 := by
    rw [← hpt]
    exact (Finset.mem_filter.mp hpS).2.1
  have hsub : (stepPairs S H).filter (fun p => d p = t) ⊆ fiber S t := by
    intro q hq
    obtain ⟨hqS,hqt⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqS).1, hqt⟩
  exact (not_lt_of_ge ((Finset.card_le_card hsub).trans (fiber_card_le_two S hnorm ht))) hmany

end W57.CircleTranslations

#print axioms W57.CircleTranslations.stepPairs_card_le
