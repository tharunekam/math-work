import F27FourPaletteCore

namespace W50.F27FourPalette

def exceptionalSix : Finset ℕ := {1,3,4,13,20,25}

def spokes (d : ℕ) : Finset Point := (neighbors true {d}).toFinset

def StarFree (d : ℕ) : Prop :=
  ∀ x ∈ spokes d, ∀ y ∈ spokes d, ∀ z ∈ spokes d,
    adjacent true exceptionalSix x y = true →
    adjacent true exceptionalSix x z = true →
    adjacent true exceptionalSix y z = false

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem star1 : StarFree 1 := by
  unfold StarFree
  decide

theorem star3 : StarFree 3 := by
  unfold StarFree
  decide

theorem star4 : StarFree 4 := by
  unfold StarFree
  decide

theorem star13 : StarFree 13 := by
  unfold StarFree
  decide

theorem star20 : StarFree 20 := by
  unfold StarFree
  decide

theorem star25 : StarFree 25 := by
  unfold StarFree
  decide


theorem starFree_of_mem {d : ℕ} (hd : d ∈ exceptionalSix) : StarFree d := by
  have hd' : d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 13 ∨ d = 20 ∨ d = 25 := by
    simpa [exceptionalSix] using hd
  rcases hd' with h | h | h | h | h | h
  · subst d; exact star1
  · subst d; exact star3
  · subst d; exact star4
  · subst d; exact star13
  · subst d; exact star20
  · subst d; exact star25

theorem mem_spokes {d : ℕ} {x : Point} (h : norm27 true x = d) :
    x ∈ spokes d := by
  unfold spokes
  apply List.mem_toFinset.mpr
  unfold neighbors
  apply List.mem_filter.mpr
  exact ⟨points_complete x, by simp [h]⟩

theorem translated_adjacent (A : Finset Point) (hA : IsPalette true A exceptionalSix)
    (o u v : Point) (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) :
    adjacent true exceptionalSix (u-o) (v-o) = true := by
  unfold adjacent
  rw [show (u-o)-(v-o)=u-v by abel]
  exact decide_eq_true (hA u hu v hv hne)

/-- In the exceptional six-label split palette, three different spokes of
one hue at any vertex of a palette-compatible set are impossible. -/
theorem no_three_spokes (A : Finset Point) (hA : IsPalette true A exceptionalSix)
    (d : ℕ) (hd : d ∈ exceptionalSix) (o u v w : Point)
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : norm27 true (u-o)=d) (h2 : norm27 true (v-o)=d)
    (h3 : norm27 true (w-o)=d) : False := by
  have h := starFree_of_mem hd
  unfold StarFree at h
  have hb := h (u-o) (mem_spokes h1) (v-o) (mem_spokes h2)
    (w-o) (mem_spokes h3)
    (translated_adjacent A hA o u v hu hv huv)
    (translated_adjacent A hA o u w hu hw huw)
  have ht := translated_adjacent A hA o v w hv hw hvw
  rw [hb] at ht
  contradiction

/-- An injective edge transport into a larger residue fiber cannot increase
the multiplicity of an individual physical label. -/
theorem fiber_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (D : Finset β) (f : α ↪ β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ E, p x → f x ∈ D ∧ q (f x)) :
    (E.filter p).card ≤ (D.filter q).card := by
  calc
    (E.filter p).card = ((E.filter p).map f).card := by simp
    _ ≤ (D.filter q).card := by
      apply Finset.card_le_card
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨x,hx,rfl⟩
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr (h x hx'.1 hx'.2)

/-- Degree two gives the correct ordered-pair rarity budget. -/
theorem degree_budget {α : Type*} (A : Finset α) (N : α → Finset α)
    (h : ∀ a ∈ A, (N a).card ≤ 2) :
    (∑ a ∈ A, (N a).card) ≤ 2 * A.card := by
  calc
    (∑ a ∈ A, (N a).card) ≤ ∑ _a ∈ A, (2 : ℕ) := by
      exact Finset.sum_le_sum (fun a ha => h a ha)
    _ = 2 * A.card := by simp [Nat.mul_comm]

/-- Division-free rank-two chart identity, before or after residue reduction. -/
theorem mixed_minor_chart {K : Type*} [CommRing K] (a b c u v w z g : K)
    (h : a*(c*g-z*w) - b*(b*g-z*u) + v*(b*w-c*u)=0) :
    (a*c-b*b)*g = c*u*v-b*(u*z+w*v)+a*w*z := by
  linear_combination h

end W50.F27FourPalette

#print axioms W50.F27FourPalette.star1
#print axioms W50.F27FourPalette.star3
#print axioms W50.F27FourPalette.star4
#print axioms W50.F27FourPalette.star13
#print axioms W50.F27FourPalette.star20
#print axioms W50.F27FourPalette.star25
#print axioms W50.F27FourPalette.starFree_of_mem
#print axioms W50.F27FourPalette.mem_spokes
#print axioms W50.F27FourPalette.translated_adjacent
#print axioms W50.F27FourPalette.no_three_spokes
#print axioms W50.F27FourPalette.fiber_card_le
#print axioms W50.F27FourPalette.degree_budget
#print axioms W50.F27FourPalette.mixed_minor_chart
