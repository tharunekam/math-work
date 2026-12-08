import Mathlib

namespace MO364725.Resume.StarObstruction

variable {P Q G H K S : Type*}
variable [AddCommGroup P] [AddCommGroup Q] [AddCommGroup G]
variable [AddCommGroup H] [AddCommGroup K] [AddCommGroup S]

/-- A nonzero active cycle cannot be represented by inactive upper inputs
when the full upper boundary is injective. -/
theorem active_cycle_not_inactive (D : P × Q →+ G × H)
    (hinj : Function.Injective D) (hz : ∀ z : P, (D (z, 0)).2 = 0)
    (y : Q) (hy : (D (0, y)).2 = 0) (hne : y ≠ 0) :
    ¬ ∃ z : P, (D (z, 0)).1 = (D (0, y)).1 := by
  rintro ⟨z, he⟩
  have hf : D (z, 0) = D (0, y) := Prod.ext he ((hz z).trans hy.symm)
  have hs : (0 : Q) = y := congrArg Prod.snd (hinj hf)
  exact hne hs.symm

/-- Saturating the inactive physical family cannot repair this obstruction
if every added boundary is already in the inactive image. -/
theorem saturated_cap_obstruction (A : G × H →+ K) (D : P × Q →+ G × H)
    (B : S →+ G) (hAD : ∀ u, A (D u) = 0)
    (hinj : Function.Injective D) (hz : ∀ z : P, (D (z, 0)).2 = 0)
    (hspan : ∀ s : S, ∃ w : P, B s = (D (w, 0)).1)
    (y : Q) (hy : (D (0, y)).2 = 0) (hne : y ≠ 0) :
    ∃ g : G, A (g, 0) = 0 ∧
      ¬ ∃ z : P, ∃ s : S, (D (z, 0)).1 + B s = g := by
  refine ⟨(D (0, y)).1, ?_, ?_⟩
  · have hp : D (0, y) = ((D (0, y)).1, 0) := Prod.ext rfl hy
    rw [← hp]
    exact hAD (0, y)
  · rintro ⟨z, s, he⟩
    obtain ⟨w, hw⟩ := hspan s
    apply active_cycle_not_inactive D hinj hz y hy hne
    refine ⟨z + w, ?_⟩
    have hs : (z + w, (0 : Q)) = (z, 0) + (w, 0) := by simp
    rw [hs, map_add]
    change (D (z, 0)).1 + (D (w, 0)).1 = (D (0, y)).1
    rw [← hw]
    exact he

/-- An upper boundary with no active kernel gives exact inactive descent,
without any cap completion. -/
theorem inactive_exact_of_active_injective (A : G × H →+ K)
    (D : P × Q →+ G × H)
    (hex : ∀ v, A v = 0 ↔ ∃ u, D u = v)
    (hz : ∀ z : P, (D (z, 0)).2 = 0)
    (hactive : ∀ y : Q, (D (0, y)).2 = 0 → y = 0) :
    ∀ g : G, A (g, 0) = 0 ↔ ∃ z : P, (D (z, 0)).1 = g := by
  intro g
  constructor
  · intro hg
    obtain ⟨⟨z, y⟩, he⟩ := (hex (g, 0)).1 hg
    have hs : (z, y) = (z, 0) + (0, y) := by simp
    have hy : (D (0, y)).2 = 0 := by
      have hp : (D (z, y)).2 = 0 := congrArg Prod.snd he
      rw [hs, map_add] at hp
      change (D (z, 0)).2 + (D (0, y)).2 = 0 at hp
      simpa only [hz, zero_add] using hp
    obtain rfl := hactive y hy
    exact ⟨z, congrArg Prod.fst he⟩
  · rintro ⟨z, he⟩
    exact (hex (g, 0)).2 ⟨(z, 0), Prod.ext he (hz z)⟩

end MO364725.Resume.StarObstruction
