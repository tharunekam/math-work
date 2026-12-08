import Mathlib

namespace MO364725.Resume.AcyclicVertexLink

variable {G H U V P Q R S : Type*}
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup U] [AddCommGroup V]
variable [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]

/-- For a degreewise split chain sequence, total and relative exactness
imply exactness of the old chains. -/
theorem exact_old_of_total_relative
    (a : G × H →+ U × V) (d : P × Q →+ G × H) (e : R × S →+ P × Q)
    (square : ∀ t, a (d t) = 0) (next : ∀ t, d (e t) = 0)
    (ha : ∀ g : G, (a (g, 0)).2 = 0)
    (hd : ∀ p : P, (d (p, 0)).2 = 0)
    (total : ∀ x, a x = 0 → ∃ y, d y = x)
    (rel : ∀ q : Q, (d (0, q)).2 = 0 → ∃ s : S, (e (0, s)).2 = q) :
    ∀ g : G, (a (g, 0)).1 = 0 ↔ ∃ p : P, (d (p, 0)).1 = g := by
  intro g
  constructor
  · intro hg
    have az : a (g, 0) = 0 := Prod.ext hg (ha g)
    obtain ⟨y, hy⟩ := total (g, 0) az
    have split : y = (y.1, 0) + (0, y.2) := by ext <;> simp
    have hq : (d (0, y.2)).2 = 0 := by
      have h := congrArg Prod.snd hy
      rw [split, map_add] at h
      change (d (y.1, 0)).2 + (d (0, y.2)).2 = 0 at h
      simpa [hd] using h
    obtain ⟨s, hs⟩ := rel y.2 hq
    let z := y - e (0, s)
    have hz : z.2 = 0 := by
      change y.2 - (e (0, s)).2 = 0
      rw [hs, sub_self]
    have dz : d z = (g, 0) := by
      change d (y - e (0, s)) = (g, 0)
      rw [map_sub, hy, next, sub_zero]
    have hp : z = (z.1, 0) := Prod.ext rfl hz
    refine ⟨z.1, ?_⟩
    rw [← hp]
    exact congrArg Prod.fst dz
  · rintro ⟨p, hp⟩
    have h : d (p, 0) = (g, 0) := Prod.ext hp (hd p)
    rw [← h]
    exact congrArg Prod.fst (square (p, 0))

/-- For a degreewise split chain sequence, total and old exactness
imply exactness of the relative chains. -/
theorem exact_relative_of_total_old
    (b : U × V →+ R × S) (a : G × H →+ U × V) (d : P × Q →+ G × H)
    (ba : ∀ x, b (a x) = 0) (ad : ∀ y, a (d y) = 0)
    (ha : ∀ g : G, (a (g, 0)).2 = 0)
    (hd : ∀ p : P, (d (p, 0)).2 = 0)
    (total : ∀ x, a x = 0 → ∃ y, d y = x)
    (old : ∀ u : U, (b (u, 0)).1 = 0 → ∃ g : G, (a (g, 0)).1 = u) :
    ∀ h : H, (a (0, h)).2 = 0 ↔ ∃ q : Q, (d (0, q)).2 = h := by
  intro h
  constructor
  · intro hh
    let u := (a (0, h)).1
    have hu : a (0, h) = (u, 0) := Prod.ext rfl hh
    have hbu : (b (u, 0)).1 = 0 := by
      rw [← hu]
      exact congrArg Prod.fst (ba (0, h))
    obtain ⟨g, hg⟩ := old u hbu
    have ag : a (g, 0) = (u, 0) := Prod.ext hg (ha g)
    let x : G × H := (0, h) - (g, 0)
    have ax : a x = 0 := by
      change a ((0, h) - (g, 0)) = 0
      rw [map_sub, hu, ag, sub_self]
    obtain ⟨y, hy⟩ := total x ax
    have split : y = (y.1, 0) + (0, y.2) := by ext <;> simp
    have hx : x.2 = h := by change h - 0 = h; exact sub_zero _
    refine ⟨y.2, ?_⟩
    have eq := congrArg Prod.snd hy
    rw [split, map_add] at eq
    change (d (y.1, 0)).2 + (d (0, y.2)).2 = x.2 at eq
    simpa [hd, hx] using eq
  · rintro ⟨q, hq⟩
    let y := d (0, q)
    have split : y = (y.1, 0) + (0, h) := by
      ext
      · simp
      · simpa [y] using hq
    have eq := congrArg Prod.snd (ad (0, q))
    change (a y).2 = 0 at eq
    rw [split, map_add] at eq
    change (a (y.1, 0)).2 + (a (0, h)).2 = 0 at eq
    simpa [ha] using eq

end MO364725.Resume.AcyclicVertexLink
