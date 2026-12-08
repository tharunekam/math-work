import Mathlib

namespace MO364725.Resume.CompatibleCapDescent

/-- Exactness, expressed by integral preimages rather than rational rank. -/
def ExactAt {U V W : Type*} [Zero W] (a : V → W) (d : U → V) : Prop :=
  ∀ v, a v = 0 ↔ ∃ u, d u = v

variable {G H K P Q S T : Type*}
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
variable [AddCommGroup P] [AddCommGroup Q] [AddCommGroup S] [AddCommGroup T]

theorem split_snd (D : P × Q →+ G × H)
    (hz : ∀ z : P, (D (z, 0)).2 = 0) (z : P) (y : Q) :
    (D (z, y)).2 = (D (0, y)).2 := by
  have hs : (z, y) = (z, 0) + (0, y) := by simp
  rw [hs, map_add]
  change (D (z, 0)).2 + (D (0, y)).2 = (D (0, y)).2
  rw [hz, zero_add]

/-- Extra compatible inactive boundaries may be used to fill projected cycles.
The new residual image is exact precisely when such fillings exist. -/
theorem augmented_residual_exact_iff (A : G × H →+ K)
    (D : P × Q →+ G × H) (B : S →+ G)
    (hex : ExactAt A D)
    (hz : ∀ z : P, (D (z, 0)).2 = 0)
    (hb : ∀ s : S, A (B s, 0) = 0) :
    ExactAt (fun g : G => A (g, 0))
      (fun u : P × S => (D (u.1, 0)).1 + B u.2) ↔
    ∀ y : Q, (D (0, y)).2 = 0 → ∃ z : P, ∃ s : S, D (z, y) = (B s, 0) := by
  constructor
  · intro hres y hy
    have ha : A (D (0, y)) = 0 := (hex _).2 ⟨(0, y), rfl⟩
    have hp : D (0, y) = ((D (0, y)).1, 0) := Prod.ext rfl hy
    rw [hp] at ha
    obtain ⟨⟨z, s⟩, hfirst⟩ := (hres _).1 ha
    have hfull : D (z, 0) + (B s, 0) = D (0, y) := by
      apply Prod.ext
      · exact hfirst
      · change (D (z, 0)).2 + 0 = (D (0, y)).2
        rw [hz, hy, add_zero]
    refine ⟨-z, s, ?_⟩
    calc
      D (-z, y) = D (-(z, 0) + (0, y)) := by simp
      _ = (B s, 0) := by
        rw [map_add, map_neg, ← hfull]
        abel
  · intro hc g
    constructor
    · intro hg
      obtain ⟨⟨z, y⟩, hzy⟩ := (hex (g, 0)).1 hg
      have hy : (D (0, y)).2 = 0 := by
        rw [← split_snd D hz z y, hzy]
      obtain ⟨w, s, hw⟩ := hc y hy
      have hs : D (z - w, 0) = (g, 0) - (B s, 0) := by
        calc
          D (z - w, 0) = D ((z, y) - (w, y)) := by simp
          _ = (g, 0) - (B s, 0) := by rw [map_sub, hzy, hw]
      refine ⟨(z - w, s), ?_⟩
      change (D (z - w, 0)).1 + B s = g
      rw [hs]
      change g - B s + B s = g
      abel
    · rintro ⟨⟨z, s⟩, rfl⟩
      have hd : A (D (z, 0)) = 0 := (hex _).2 ⟨(z, 0), rfl⟩
      have hp : D (z, 0) = ((D (z, 0)).1, 0) := Prod.ext rfl (hz z)
      rw [hp] at hd
      change A ((D (z, 0)).1 + B s, 0) = 0
      calc
        A ((D (z, 0)).1 + B s, 0) = A (((D (z, 0)).1, 0) + (B s, 0)) := by simp
        _ = 0 := by rw [map_add, hd, hb s, add_zero]

/-- A family of cap fillings need not be a third exact boundary. It suffices
that its projected inputs generate the active cycles and its boundary
lies in the enlarged inactive image. -/
theorem augmented_residual_exact_of_caps (A : G × H →+ K)
    (D : P × Q →+ G × H) (B : S →+ G)
    (E : T →+ P × Q) (F : T →+ S)
    (hex : ExactAt A D)
    (hz : ∀ z : P, (D (z, 0)).2 = 0)
    (hb : ∀ s : S, A (B s, 0) = 0)
    (hfill : ∀ t : T, D (E t) = (B (F t), 0))
    (hcycles : ∀ y : Q, (D (0, y)).2 = 0 → ∃ t : T, (E t).2 = y) :
    ExactAt (fun g : G => A (g, 0))
      (fun u : P × S => (D (u.1, 0)).1 + B u.2) := by
  apply (augmented_residual_exact_iff A D B hex hz hb).2
  intro y hy
  obtain ⟨t, ht⟩ := hcycles y hy
  refine ⟨(E t).1, F t, ?_⟩
  have hp : E t = ((E t).1, y) := Prod.ext rfl ht
  rw [← hp]
  exact hfill t

/-- The two active cap-face compatibility tests force equality of all three
middle membership bits at a retained lower row. -/
theorem cap_membership_from_two_tests {a b c : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ a = c) ∨ (a = c ∧ b = c)) :
    a = b ∧ a = c ∧ b = c := by
  rcases h with h | h | h
  · exact ⟨h.1, h.1.trans h.2, h.2⟩
  · exact ⟨h.1, h.2, h.1.symm.trans h.2⟩
  · exact ⟨h.1.trans h.2.symm, h.1, h.2⟩

end MO364725.Resume.CompatibleCapDescent
