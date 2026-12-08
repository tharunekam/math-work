import Mathlib

namespace MO364725.Resume.DuplicatePair

variable {K B R S : Type*}
variable [AddCommGroup K] [AddCommGroup B] [AddCommGroup R] [AddCommGroup S]

/-- A family whose coordinate projection is bijective, together with
a basis of the complementary kernel, yields an integral basis. -/
theorem lift_basis
    (i : K →+ B) (f : B →+ R) (d : S →+ B) (g : S →+ R)
    (hi : Function.Injective i)
    (exactness : ∀ b : B, f b = 0 ↔ ∃ a : K, i a = b)
    (comm : ∀ s : S, f (d s) = g s)
    (hg : Function.Bijective g) :
    Function.Bijective (fun p : K × S => i p.1 + d p.2) := by
  have hz (a : K) : f (i a) = 0 := (exactness (i a)).mpr ⟨a, rfl⟩
  constructor
  · intro p q hpq
    have hs : p.2 = q.2 := hg.1 (by
      have h := congrArg f hpq
      simpa only [map_add, hz, zero_add, comm] using h)
    have ha : p.1 = q.1 := hi (add_right_cancel (by
      simpa only [hs] using hpq))
    exact Prod.ext ha hs
  · intro b
    obtain ⟨s, hs⟩ := hg.2 (f b)
    have hzero : f (b - d s) = 0 := by rw [map_sub, comm, hs, sub_self]
    obtain ⟨a, ha⟩ := (exactness (b - d s)).mp hzero
    refine ⟨(a, s), ?_⟩
    change i a + d s = b
    rw [ha, sub_add_cancel]

end MO364725.Resume.DuplicatePair
