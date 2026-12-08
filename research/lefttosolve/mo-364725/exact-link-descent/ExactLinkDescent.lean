import Mathlib

namespace MO364725.Resume.ExactLinkDescent

/-- Exactness at the middle object, with an explicit integral preimage. -/
def ExactAt {U V W : Type*} [Zero W] (a : V → W) (d : U → V) : Prop :=
  ∀ v, a v = 0 ↔ ∃ u, d u = v

variable {G H K P Q T : Type*}
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
variable [AddCommGroup P] [AddCommGroup Q] [AddCommGroup T]

/-- The second coordinate of the boundary ignores the inactive input. -/
theorem split_snd (D : P × Q →+ G × H)
    (hz : ∀ z : P, (D (z, 0)).2 = 0) (z : P) (y : Q) :
    (D (z, y)).2 = (D (0, y)).2 := by
  have hs : (z, y) = (z, 0) + (0, y) := by simp
  rw [hs, map_add]
  change (D (z, 0)).2 + (D (0, y)).2 = (D (0, y)).2
  rw [hz, zero_add]

/-- Exactness descends precisely when every cycle of the active projected
boundary lifts to a relation of the original boundary. -/
theorem residual_exact_iff_cycles (A : G × H →+ K)
    (D : P × Q →+ G × H) (hex : ExactAt A D)
    (hz : ∀ z : P, (D (z, 0)).2 = 0) :
    ExactAt (fun g : G => A (g, 0)) (fun z : P => (D (z, 0)).1) ↔
      ∀ y : Q, (D (0, y)).2 = 0 → ∃ z : P, D (z, y) = 0 := by
  constructor
  · intro hres y hy
    have ha : A (D (0, y)) = 0 := (hex _).2 ⟨(0, y), rfl⟩
    have hp : D (0, y) = ((D (0, y)).1, 0) := Prod.ext rfl hy
    rw [hp] at ha
    obtain ⟨z, hfirst⟩ := (hres _).1 ha
    have heq : D (z, 0) = D (0, y) :=
      Prod.ext hfirst ((hz z).trans hy.symm)
    refine ⟨-z, ?_⟩
    calc
      D (-z, y) = D (-(z, 0) + (0, y)) := by simp
      _ = 0 := by rw [map_add, map_neg, heq, neg_add_cancel]
  · intro hc g
    constructor
    · intro hg
      obtain ⟨⟨z, y⟩, hzy⟩ := (hex (g, 0)).1 hg
      have hy : (D (0, y)).2 = 0 := by
        rw [← split_snd D hz z y, hzy]
      obtain ⟨w, hw⟩ := hc y hy
      have hs : D (z - w, 0) = (g, 0) := by
        calc
          D (z - w, 0) = D ((z, y) - (w, y)) := by simp
          _ = (g, 0) := by rw [map_sub, hzy, hw, sub_zero]
      exact ⟨z - w, congrArg Prod.fst hs⟩
    · rintro ⟨z, hg⟩
      exact (hex (g, 0)).2 ⟨(z, 0), Prod.ext hg (hz z)⟩

/-- If the projected active boundary is injective, the residual pair is exact. -/
theorem residual_exact_of_active_injective (A : G × H →+ K)
    (D : P × Q →+ G × H) (hex : ExactAt A D)
    (hz : ∀ z : P, (D (z, 0)).2 = 0)
    (hinj : ∀ y : Q, (D (0, y)).2 = 0 → y = 0) :
    ExactAt (fun g : G => A (g, 0)) (fun z : P => (D (z, 0)).1) := by
  apply (residual_exact_iff_cycles A D hex hz).2
  intro y hy
  obtain rfl := hinj y hy
  exact ⟨0, D.map_zero⟩

/-- With a third exact boundary, residual exactness is equivalent to exactness
on the active projected input, not merely generation by primitive columns. -/
theorem residual_exact_iff_link_exact (A : G × H →+ K)
    (D : P × Q →+ G × H) (E : T →+ P × Q)
    (hex : ExactAt A D) (hnext : ExactAt D E)
    (hz : ∀ z : P, (D (z, 0)).2 = 0) :
    ExactAt (fun g : G => A (g, 0)) (fun z : P => (D (z, 0)).1) ↔
      ExactAt (fun y : Q => (D (0, y)).2) (fun t : T => (E t).2) := by
  rw [residual_exact_iff_cycles A D hex hz]
  constructor
  · intro hc y
    constructor
    · intro hy
      obtain ⟨z, hd⟩ := hc y hy
      obtain ⟨t, ht⟩ := (hnext (z, y)).1 hd
      exact ⟨t, congrArg Prod.snd ht⟩
    · rintro ⟨t, ht⟩
      have hd : D (E t) = 0 := (hnext _).2 ⟨t, rfl⟩
      have hp : E t = ((E t).1, y) := Prod.ext rfl ht
      rw [hp] at hd
      calc
        (D (0, y)).2 = (D ((E t).1, y)).2 := (split_snd D hz (E t).1 y).symm
        _ = 0 := congrArg Prod.snd hd
  · intro hl y hy
    obtain ⟨t, ht⟩ := (hl y).1 hy
    have hd : D (E t) = 0 := (hnext _).2 ⟨t, rfl⟩
    have hp : E t = ((E t).1, y) := Prod.ext rfl ht
    rw [hp] at hd
    exact ⟨(E t).1, hd⟩

end MO364725.Resume.ExactLinkDescent
