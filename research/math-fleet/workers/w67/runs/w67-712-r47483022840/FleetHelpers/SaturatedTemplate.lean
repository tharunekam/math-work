import Std

/-! Local structure of inclusion-maximal tetrahedron-free coloured templates.
An arc i→j records the word iij. A face i,j,k records a word with three
different colours. A repeated loop would be a monochromatic tetrahedron. -/
namespace FleetHelpers.SaturatedTemplate
universe u

structure Rule (I : Type u) where
  arc : I → I → Prop
  face : I → I → I → Prop
  oriented : ∀ i j, arc i j → arc j i → False
  fan_free : ∀ i j k, arc i j → arc i k → face i j k → False

/-- Exactly the four possible blockers when a missing distinct face i,j,k
is added to a free template. They correspond to a fourth colour i,j,k,
or a genuinely different fourth colour l. -/
def Blocked {I : Type u} (T : Rule I) (i j k : I) : Prop :=
  (T.arc i j ∧ T.arc i k) ∨ (T.arc j i ∧ T.arc j k) ∨
  (T.arc k i ∧ T.arc k j) ∨
  ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ T.face i j l ∧ T.face i k l ∧ T.face j k l

/-- Distinct-face saturation. Inclusion-maximality also requires saturation
of repeated words. Distinct-face saturation alone suffices for the theorem. -/
def Saturated {I : Type u} (T : Rule I) : Prop :=
  ∀ i j k, i ≠ j → k ≠ i → k ≠ j → T.face i j k ∨ Blocked T i j k

def Compatible {I : Type u} (T : Rule I) (i j : I) : Prop :=
  ¬T.arc i j ∧ ¬T.arc j i ∧
  ∀ k, k ≠ i → k ≠ j → T.face i j k → T.arc i k ∧ T.arc j k

/-- If at least one outward repeated word is present, a compatible pair
leaves no possible tetrahedron blocking the corresponding distinct word. -/
theorem no_blocker {I : Type u} {T : Rule I} {i j k : I} (hc : Compatible T i j)
    (hr : T.arc i k ∨ T.arc j k) : ¬Blocked T i j k := by
  intro hblock
  rcases hblock with ⟨h,_⟩ | ⟨h,_⟩ | ⟨hki,hkj⟩ | ⟨l,hli,hlj,_,hijl,hikl,hjkl⟩
  · exact hc.1 h
  · exact hc.2.1 h
  · rcases hr with hi | hj
    · exact T.oriented i k hi hki
    · exact T.oriented j k hj hkj
  · obtain ⟨hil,hjl⟩ := hc.2.2 l hli hlj hijl
    rcases hr with hi | hj
    · exact T.fan_free i k l hi hil hikl
    · exact T.fan_free j k l hj hjl hjkl

theorem column_equivalences {I : Type u} {T : Rule I} (sat : Saturated T) {i j : I}
    (hne : i ≠ j) (hc : Compatible T i j) (k : I) (hki : k ≠ i) (hkj : k ≠ j) :
    (T.face i j k ↔ T.arc i k) ∧ (T.face i j k ↔ T.arc j k) := by
  have fill (h : T.arc i k ∨ T.arc j k) : T.face i j k :=
    (sat i j k hne hki hkj).resolve_right (no_blocker hc h)
  exact ⟨⟨fun h => (hc.2.2 k hki hkj h).1, fun h => fill (Or.inl h)⟩,
    ⟨fun h => (hc.2.2 k hki hkj h).2, fun h => fill (Or.inr h)⟩⟩

/-- All compatible colour pairs in a saturated template have identical
out-neighbourhoods for repeated words. This includes the diagonal columns. -/
theorem identical_outgoing {I : Type u} {T : Rule I} (sat : Saturated T) {i j : I}
    (hne : i ≠ j) (hc : Compatible T i j) : T.arc i = T.arc j := by
  classical
  funext k
  apply propext
  by_cases hi : k = i
  · subst k
    exact ⟨fun h => False.elim (T.oriented i i h h), fun h => False.elim (hc.2.1 h)⟩
  by_cases hj : k = j
  · subst k
    exact ⟨fun h => False.elim (hc.1 h), fun h => False.elim (T.oriented j j h h)⟩
  obtain ⟨h₁,h₂⟩ := column_equivalences sat hne hc k hi hj
  exact h₁.symm.trans h₂

end FleetHelpers.SaturatedTemplate
