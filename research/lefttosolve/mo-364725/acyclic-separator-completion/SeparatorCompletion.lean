import Mathlib

namespace MO364725.Resume.SeparatorCompletion

variable {G H U V P Q : Type*}
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup U]
variable [AddCommGroup V] [AddCommGroup P] [AddCommGroup Q]

/-- Exactness lifts from the old chains and their relative quotient. -/
theorem exact_of_relative (A : G × H →+ U × V) (D : P × Q →+ G × H)
    (hAD : ∀ x, A (D x) = 0)
    (hA : ∀ g : G, (A (g, 0)).2 = 0)
    (hD : ∀ p : P, (D (p, 0)).2 = 0)
    (old : ∀ g : G, (A (g, 0)).1 = 0 → ∃ p : P, (D (p, 0)).1 = g)
    (rel : ∀ h : H, (A (0, h)).2 = 0 → ∃ q : Q, (D (0, q)).2 = h) :
    ∀ x : G × H, A x = 0 ↔ ∃ y : P × Q, D y = x := by
  intro x
  constructor
  · intro hx
    have split : x = (x.1, 0) + (0, x.2) := by ext <;> simp
    have hr : (A (0, x.2)).2 = 0 := by
      have e := congrArg Prod.snd hx
      rw [split, map_add] at e
      change (A (x.1, 0)).2 + (A (0, x.2)).2 = 0 at e
      simpa [hA] using e
    obtain ⟨q, hq⟩ := rel x.2 hr
    let z := x - D (0, q)
    have hz : z.2 = 0 := by
      change x.2 - (D (0, q)).2 = 0
      rw [hq, sub_self]
    have hzero : A z = 0 := by
      change A (x - D (0, q)) = 0
      rw [map_sub, hx, hAD, sub_zero]
    have hpair : z = (z.1, 0) := Prod.ext rfl hz
    have hfirst : (A (z.1, 0)).1 = 0 := by
      rw [← hpair]
      exact congrArg Prod.fst hzero
    obtain ⟨p, hp⟩ := old z.1 hfirst
    have hd : D (p, 0) = z := Prod.ext hp (by rw [hD, hz])
    refine ⟨(p, 0) + (0, q), ?_⟩
    rw [map_add, hd]
    change x - D (0, q) + D (0, q) = x
    exact sub_add_cancel _ _
  · rintro ⟨y, rfl⟩
    exact hAD y

/-- A relative cone contraction gives the needed quotient exactness. -/
theorem exact_of_contraction {C B E : Type*}
    [AddCommGroup C] [AddCommGroup B] [AddCommGroup E]
    (a : C →+ B) (d : E →+ C) (h : C →+ E) (k : B →+ C)
    (square : ∀ e, a (d e) = 0)
    (contract : ∀ c, d (h c) + k (a c) = c) :
    ∀ c, a c = 0 ↔ ∃ e, d e = c := by
  intro c
  constructor
  · intro hc
    refine ⟨h c, ?_⟩
    simpa [hc] using contract c
  · rintro ⟨e, rfl⟩
    exact square e

end MO364725.Resume.SeparatorCompletion
