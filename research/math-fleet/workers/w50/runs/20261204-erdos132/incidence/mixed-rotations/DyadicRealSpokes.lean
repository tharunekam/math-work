import Mathlib

namespace Erdos132.DyadicRealSpokes

open scoped ComplexConjugate

/-- For an actual real observer x, the inverse coordinate is an affine
function of the inverse S-unit spoke. This identity provides the numerator
used in the finite real-coordinate cutoff. -/
theorem recover {w x γ : ℂ} (hw : w ≠ 0) (hx : x ≠ 0)
    (hγ : γ ≠ 1) (realRay : γ*w*(x-conj w) = conj w*(x-w)) :
    x⁻¹ = (conj w)⁻¹ + (w⁻¹-(conj w)⁻¹)/(1-γ) := by
  have hc : conj w ≠ 0 := fun h => hw ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  have hd : 1-γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  field_simp [hw,hc,hx,hd]
  first | linear_combination realRay | linear_combination -realRay

/-- Telescoping powers on the unit circle transfers a small chord estimate
to a power for which the root-of-unity factor disappears. -/
theorem power_chord (z : ℂ) (unit : ‖z‖=1) (n : ℕ) :
    ‖1-z^n‖ ≤ n*‖1-z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have identity : (1-z^(n+1))=(1-z^n)+z^n*(1-z) := by rw [pow_succ]; ring
    have term : ‖z^n*(1-z)‖ = ‖1-z‖ := by simp [norm_pow,unit]
    calc
      ‖1-z^(n+1)‖ = ‖(1-z^n)+z^n*(1-z)‖ := by rw [identity]
      _ ≤ ‖1-z^n‖+‖z^n*(1-z)‖ := norm_add_le _ _
      _ ≤ (n:ℝ)*‖1-z‖+‖1-z‖ := by rw [term]; exact add_le_add ih le_rfl
      _ = (n+1:ℕ)*‖1-z‖ := by push_cast; ring

/-- A distinct reduced rational is separated from a reference fraction.
The first bound comes from a certified nonzero integer determinant. -/
theorem separation {q Q p P ω : ℝ} (Qpos : 0<Q)
    (det : 1 ≤ abs (q*P-p*Q)) (approx : abs (q*(P-Q*ω)) < 1/2) :
    1/(2*Q) < abs (q*ω-p) := by
  have identity : q*P-p*Q = q*(P-Q*ω) + Q*(q*ω-p) := by ring
  have triangle := abs_add_le (q*(P-Q*ω)) (Q*(q*ω-p))
  rw [←identity,abs_mul Q (q*ω-p),abs_of_pos Qpos] at triangle
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*Q)).mpr
  nlinarith

/-- A clique may use at most one vertex per color in a partition into
independent sets. This is the population bound used in the exact search. -/
theorem coloring {α β : Type*} [DecidableEq β] (S : Finset α) (colors : Finset β)
    (color : α → β) (inside : ∀ x∈S, color x∈colors)
    (separate : Set.InjOn color S) : S.card ≤ colors.card := by
  classical
  have sub : S.image color ⊆ colors := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact inside x hx
  calc
    S.card = (S.image color).card := (Finset.card_image_of_injOn separate).symm
    _ ≤ colors.card := Finset.card_le_card sub

#print axioms recover
#print axioms power_chord
#print axioms separation
#print axioms coloring

end Erdos132.DyadicRealSpokes
