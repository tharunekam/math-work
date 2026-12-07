prelude
import Init.Data.Fin.Lemmas

namespace W102.SignedSteinerPeriod

abbrev T := Fin 3
abbrev V (ι : Type) := ι → T
def zero {ι : Type} : V ι := fun _ => 0
def add {ι : Type} (a b : V ι) : V ι := fun i => a i + b i
def sub {ι : Type} (a b : V ι) : V ι := fun i => a i + 2 * b i

/-- A physical triple assigns its point sum to each cyclically oriented difference. -/
structure SignedLine {ι : Type} (D : V ι → V ι) (u v w : V ι) : Prop where
  first : D (sub v u) = add (add u v) w
  second : D (sub w v) = add (add u v) w
  third : D (sub u w) = add (add u v) w

private theorem zero_add_trit : ∀ d : T, 0 + d = d := by decide
private theorem sub_zero_trit : ∀ d : T, d + 2 * 0 = d := by decide
private theorem plus_trit : ∀ d z : T, d + (d + z) = z + 2*d := by decide
private theorem minus_trit : ∀ d z : T, d + 2*(d+z) = 0+2*z := by decide
private theorem zero_add {ι : Type} (d : V ι) : add zero d = d :=
  funext (fun i => zero_add_trit (d i))
private theorem sub_zero {ι : Type} (d : V ι) : sub d zero = d :=
  funext (fun i => sub_zero_trit (d i))

theorem add_and_sub_on_line {ι : Type} (D : V ι → V ι) (d z : V ι)
    (h : SignedLine D zero d z) :
    D (add d (D d)) = D d ∧ D (sub d (D d)) = D d := by
  have first := h.first
  rw [sub_zero, zero_add] at first
  have second := h.second
  rw [zero_add] at second
  have third := h.third
  rw [zero_add] at third
  have plus_id : add d (add d z) = sub z d := funext (fun i => plus_trit (d i) (z i))
  have minus_id : sub d (add d z) = sub zero z := funext (fun i => minus_trit (d i) (z i))
  constructor
  · rw [first, plus_id, second]
  · rw [first, minus_id, third]

/-- Coverage of pairs at the origin supplies a signed line for each nonzero difference. -/
theorem required_invariance {ι : Type} (D : V ι → V ι)
    (covered : ∀ d : V ι, d ≠ zero → ∃ z, SignedLine D zero d z)
    (d : V ι) (hne : d ≠ zero) :
    D (add d (D d)) = D d ∧ D (sub d (D d)) = D d := by
  obtain ⟨z,h⟩ := covered d hne
  exact add_and_sub_on_line D d z h

theorem incompatible_evaluation {ι : Type} (D : V ι → V ι)
    (covered : ∀ d : V ι, d ≠ zero → ∃ z, SignedLine D zero d z)
    (d : V ι) (hne : d ≠ zero)
    (mismatch : D (add d (D d)) ≠ D d ∨ D (sub d (D d)) ≠ D d) : False := by
  have both := required_invariance D covered d hne
  exact mismatch.elim (fun bad => bad both.1) (fun bad => bad both.2)

end W102.SignedSteinerPeriod
