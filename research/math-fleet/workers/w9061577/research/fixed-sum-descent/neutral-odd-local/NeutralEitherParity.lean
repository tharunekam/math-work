import NeutralLocal

namespace SquarePyramidal.NeutralLocal

private theorem odd_even (k g a b x : ℤ) :
    difference (2*k+1) (4*g) (2*a+1) (2*b) x ≠ 0 := by
  intro h
  unfold difference at h
  ring_nf at h
  omega

private theorem even_odd (k g a b x : ℤ) :
    difference (2*k+1) (4*g) (2*a) (2*b+1) x ≠ 0 := by
  intro h
  unfold difference at h
  ring_nf at h
  omega

private theorem odd_odd (k g a b x : ℤ) :
    difference (2*k+1) (4*g) (2*a+1) (2*b+1) x ≠ 0 := by
  intro h
  unfold difference at h
  ring_nf at h
  omega

/-- The complementary normalization, with odd S and 4 dividing B, also
precludes an integral abscissa on every nonidentity double. -/
theorem no_integral_double_odd_coefficient (k g u v x : ℤ) (prim : u%2=1 ∨ v%2=1) :
    difference (2*k+1) (4*g) u v x ≠ 0 := by
  by_cases hu : u%2=1
  · obtain ⟨a, rfl⟩ : ∃ a : ℤ, u=2*a+1 := ⟨u/2, by omega⟩
    by_cases hv : v%2=1
    · obtain ⟨b, rfl⟩ : ∃ b : ℤ, v=2*b+1 := ⟨v/2, by omega⟩
      exact odd_odd k g a b x
    · obtain ⟨b, rfl⟩ : ∃ b : ℤ, v=2*b := ⟨v/2, by omega⟩
      exact odd_even k g a b x
  · have hv := prim.resolve_left hu
    obtain ⟨a, rfl⟩ : ∃ a : ℤ, u=2*a := ⟨u/2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℤ, v=2*b+1 := ⟨v/2, by omega⟩
    exact even_odd k g a b x

theorem neither_normalization (S B u v x : ℤ)
    (model : (∃ k g : ℤ, S=2*k+1 ∧ B=4*g) ∨ (∃ k g : ℤ, S=4*k+2 ∧ B=64*g))
    (prim : u%2=1 ∨ v%2=1) : difference S B u v x ≠ 0 := by
  rcases model with ⟨k,g,rfl,rfl⟩ | ⟨k,g,rfl,rfl⟩
  · exact no_integral_double_odd_coefficient k g u v x prim
  · exact no_integral_double k g u v x prim

#print axioms no_integral_double_odd_coefficient
#print axioms neither_normalization
end SquarePyramidal.NeutralLocal
