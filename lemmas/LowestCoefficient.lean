import Init

namespace LowestCoefficient

private theorem next_power (p : Int) {i j : Nat} (h : i < j) :
    ∃ u : Int, p ^ j = p ^ i * p * u := by
  refine ⟨p ^ (j - (i + 1)), ?_⟩
  conv => lhs; rw [show j = (i + 1) + (j - (i + 1)) from by omega, Int.pow_add, Int.pow_succ]

/-- If every exponent in the tail exceeds m, the tail product is one
modulo the next power of the base. -/
theorem tail_product (p : Int) (m : Nat) (tail : List Nat)
    (higher : ∀ j ∈ tail, m < j) :
    ∃ u : Int, (tail.map (fun j => 1 - 2 * p ^ j)).prod = 1 + p ^ m * p * u := by
  induction tail with
  | nil => exact ⟨0, by simp⟩
  | cons j rest ih =>
    obtain ⟨r, hr⟩ := next_power p (higher j (by simp))
    obtain ⟨u, hu⟩ := ih (fun i hi => higher i (List.mem_cons_of_mem j hi))
    refine ⟨u - 2 * r - 2 * r * (p ^ m * p) * u, ?_⟩
    rw [List.map_cons, List.prod_cons, hu, hr]
    grind

private theorem separated_digits {p : Int} (hp : 3 < p) (m b : Nat) (u v c : Int)
    (hc : c = 1 ∨ c = -1) :
    p ^ m * (-2 + p * u) ≠ p ^ b * (c + p * v) := by
  intro eq
  have hnot (i : Int) (hi : 0 < i) (hit : i ≤ 3) : ¬p ∣ i := by
    intro hd
    have := Int.le_of_dvd hi hd
    omega
  have hnon (s : Nat) : p ^ s ≠ 0 := Int.pow_ne_zero (by omega)
  by_cases h : m = b
  · subst b
    have he := Int.eq_of_mul_eq_mul_left (hnon m) eq
    have hd : p ∣ 2 + c := ⟨u-v, by grind⟩
    exact (hnot (2+c) (by omega) (by omega)) hd
  · by_cases hl : m < b
    · obtain ⟨k, hk⟩ := next_power p hl
      have e : p ^ m * (-2 + p * u) = p ^ m * (p * k * (c + p * v)) := by
        rw [eq, hk]; grind
      have he := Int.eq_of_mul_eq_mul_left (hnon m) e
      have hd : p ∣ 2 := ⟨u - k * (c + p * v), by grind⟩
      exact hnot 2 (by decide) (by decide) hd
    · obtain ⟨k, hk⟩ := next_power p (show b < m by omega)
      have e : p ^ b * (c + p * v) = p ^ b * (p * k * (-2 + p * u)) := by
        rw [← eq, hk]; grind
      have he := Int.eq_of_mul_eq_mul_left (hnon b) e
      have hd : p ∣ c := ⟨k * (-2 + p*u) - v, by grind⟩
      rcases hc with rfl | rfl
      · exact hnot 1 (by decide) (by decide) hd
      · obtain ⟨x,hx⟩ := hd
        exact hnot 1 (by decide) (by decide) ⟨-x, by grind⟩

/-- A product with a single least exponent has first nonconstant base-p
coefficient minus two, so it cannot have first coefficient plus or minus one
at any exponent. The factors are written with constant coefficient one. -/
theorem unique_minimum_obstruction (p : Int) (hp : 3 < p) (m b : Nat)
    (tail : List Nat) (higher : ∀ j ∈ tail, m < j) (c v : Int)
    (hc : c = 1 ∨ c = -1) :
    (1 - 2 * p ^ m) * (tail.map (fun j => 1 - 2 * p ^ j)).prod ≠
      1 + p ^ b * (c + p*v) := by
  obtain ⟨u, hu⟩ := tail_product p m tail higher
  rw [hu]
  intro he
  apply separated_digits hp m b (u - 2 * p^m * u) v c hc
  grind

end LowestCoefficient
