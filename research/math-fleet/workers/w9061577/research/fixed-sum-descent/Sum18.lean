import Mathlib

namespace W9061577.Sum18

def form {R : Type*} [CommRing R] (s t : R) : R :=
  52*s^4+112*s^3*t+168*s^2*t^2-2456*s*t^3-1367*t^4

/-- The cover's homogeneous abscissa numerator divided by four. -/
def quarter {R : Type*} [CommRing R] (s t : R) : R :=
  -6048*s^4+588816*s^3*t+970380*s^2*t^2+379512*s*t^3+3737448*t^4

private theorem residues : ∀ s t w : ZMod 8,
    (quarter (2*s+1) t + 27*(2*w+1)*form (2*s+1) t ≠ 0) ∧
    (quarter s (2*t+1) + 27*(2*w+1)*form s (2*t+1) ≠ 0) := by decide

theorem cover_cannot_be_source (s t z : ℤ) (hprim : Odd s ∨ Odd t) (hz : Odd z) :
    4*quarter s t ≠ (-108)*z*form s t := by
  intro h
  have h₀ : quarter s t+27*z*form s t=0 := by linarith
  have hm := congrArg (Int.castRingHom (ZMod 8)) h₀
  obtain ⟨w,hw⟩ := hz
  subst z
  rcases hprim with ⟨a,ha⟩ | ⟨b,hb⟩
  · subst s
    apply (residues (a : ZMod 8) t w).1
    norm_num [quarter,form] at hm ⊢
    exact hm
  · subst t
    apply (residues (s : ZMod 8) b w).2
    norm_num [quarter,form] at hm ⊢
    exact hm

end W9061577.Sum18
