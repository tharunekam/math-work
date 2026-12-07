import TangentMatchingAll

namespace TangentMatchingSplit

inductive IncidenceType : Bool → Nat → Prop where
  | ordinary (k : Nat) (bound : k ≤ 4) : IncidenceType false k
  | triple : IncidenceType true 2

theorem region_for_type {t : Bool} {k j : Nat} (ht : IncidenceType t k)
    (hj : j < 20) : atDegree j t k = true := by
  obtain ⟨a, b, c, d, e, f⟩ := all_projected_types j hj
  cases ht with
  | ordinary k hk =>
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases cases with h | h | h | h | h <;> subst k <;> assumption
  | triple => exact f

theorem all_admissible_weights {t : Bool} {k j : Nat} {xs : List Nat}
    (ht : IncidenceType t k) (hj : j < 20) (hs : SortedWeights 1 xs)
    (length_ok : xs.length = if t then 1 else k) : test t k j xs.reverse = true := by
  have ready : extensions t k j xs.length 1 [] = true := by
    rw [length_ok]
    exact region_for_type ht hj
  simpa using finite_check_sound hs [] ready

/-- The integer pointwise matching-dual inequality for every numerically admissible plane type. -/
theorem pointwise_component_bound {t : Bool} {k j : Nat} {xs : List Nat}
    (ht : IncidenceType t k) (hj : j < 20) (hs : SortedWeights 1 xs)
    (length_ok : xs.length = if t then 1 else k)
    (lo : xs.sum + (4 - xs.length) ≤ 19+k-j)
    (hi : 19+k-j ≤ xs.sum + 9*(4 - xs.length)) :
    2244 * ((19+k-j : Nat) : Int) ≤
      46032 + ((if k == 4 then 564 else 0) - (if k == 1 then 141 else 0)) -
      60*(j : Int) + (xs.map (fun a => value t a j)).sum := by
  have good := all_admissible_weights ht hj hs length_ok
  simpa [test, lo, hi, List.map_reverse] using good

end TangentMatchingSplit
