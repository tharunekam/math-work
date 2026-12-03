import Elementary

namespace MO121687.Full
open Finset MvPolynomial

/-- The ordinary binomial polynomial for the repeated coordinates, with the
summand omitted when more distinguished coordinates were picked than allowed. -/
def tailTerm {R : Type*} [CommSemiring R] (h s l : ℕ) (c : R) : R :=
  if l ≤ s then (h.choose (s-l):R)*c^(s-l) else 0

def threeElem {R : Type*} [CommSemiring R] (h s : ℕ) (a b c : R) : R :=
  tailTerm h s 0 c + a * tailTerm h s 1 c + b * tailTerm h s 1 c +
    a*b * tailTerm h s 2 c

theorem elem_three {R : Type*} [CommSemiring R] (a b c : R) (h s : ℕ) :
    elem (a::b::List.replicate h c) s = threeElem h s a b c := by
  cases s with
  | zero => simp [threeElem,tailTerm]
  | succ s =>
    cases s with
    | zero => simp [threeElem,tailTerm,elem,elem_replicate]; ring
    | succ k =>
      simp [threeElem,tailTerm,elem,elem_replicate]
      ring

/-- Four indicator-indexed terms, as used by monomial certificates. -/
theorem threeElem_flags {R : Type*} [CommSemiring R] (a b c : R) (h s : ℕ) :
    threeElem h s a b c =
      ∑ i ∈ range 2, ∑ j ∈ range 2, a^i*b^j*tailTerm h s (i+j) c := by
  simp [threeElem,sum_range_succ]
  ring

#print axioms elem_three
#print axioms threeElem_flags
end MO121687.Full
