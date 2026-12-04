import Mathlib.Init

/-!
Arithmetic support for OEIS A373611, developed from the w06 reflection draft
`20261201T1516Z-reflection-sparsity/ReflectiveRoot.lean` (blob
`4aa3da17a8f05ccbae29a375f716a06389a097e8`). The function below reproduces
`OMA.S_oeis_a373611.polygonal` as a natural-number expression from the canonical
statement at Git blob `053ecc43fae339b261d08774d37d257b8dcf5a17`.
-/
namespace OMA.W06Research.A373611

/-- The polygonal polynomial with natural subtraction and division. -/
def polygonal (k : Nat) : Nat := k * (7 * k - 5) / 2

/-- The exact natural polygonal definition, transported to integers. -/
theorem twice_polygonal_int (k : Nat) :
    2 * (polygonal k : Int) = (k : Int) * (7 * (k : Int) - 5) := by
  by_cases hk : k = 0
  · subst k
    decide
  · have hs : 5 ≤ 7 * k := by omega
    have hp : (k * (7 * k - 5)) % 2 = 0 := by
      rw [Nat.mul_mod]
      rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h
      · simp [h]
      · have hz : (7 * k - 5) % 2 = 0 := by omega
        simp [hz]
    have ht : 2 * polygonal k = k * (7 * k - 5) := by
      unfold polygonal
      omega
    have hc := congrArg (fun z : Nat => (z : Int)) ht
    simpa [Int.natCast_mul, Int.natCast_sub hs] using hc

/-- Reflection preserves the polygonal value modulo `m`, even at index zero. -/
theorem polygonal_reflection_dvd (k l m : Nat) (j : Int)
    (h : 7 * ((k : Int) + (l : Int)) - 5 = 2 * (m : Int) * j) :
    (m : Int) ∣ (polygonal k : Int) - (polygonal l : Int) := by
  refine ⟨j * ((k : Int) - (l : Int)), ?_⟩
  have hk := twice_polygonal_int k
  have hl := twice_polygonal_int l
  have hp : (2 : Int) * ((polygonal k : Int) - (polygonal l : Int)) =
      2 * ((m : Int) * (j * ((k : Int) - (l : Int)))) := by
    calc
      _ = (k : Int) * (7 * (k : Int) - 5) - (l : Int) * (7 * (l : Int) - 5) := by
        rw [Int.mul_sub, hk, hl]
      _ = ((k : Int) - (l : Int)) * (7 * ((k : Int) + (l : Int)) - 5) := by grind
      _ = _ := by rw [h]; grind
  omega

/-- Reflect an index in the interval of length `2m`. -/
theorem reflection_pair (k m s : Nat) (hk : k < 2 * m) (hs : s < 2 * m) :
    ∃ l : Nat, l < 2 * m ∧ (k + l = s ∨ k + l = s + 2 * m) := by
  by_cases h : k ≤ s
  · exact ⟨s - k, by omega, Or.inl (by omega)⟩
  · exact ⟨s + 2 * m - k, by omega, Or.inr (by omega)⟩

/-- An admissible reflection supplies an index with a smaller upper bound. -/
theorem small_reflected_root (k m s j : Nat)
    (hk : k < 2 * m) (hs : s < 2 * m) (hj : j ≤ 4)
    (he : 7 * s = 5 + 2 * m * j) :
    ∃ l : Nat, l < 2 * m ∧ 14 * l ≤ 22 * m + 5 ∧
      (m : Int) ∣ (polygonal l : Int) - (polygonal k : Int) := by
  obtain ⟨l, hl, hkl⟩ := reflection_pair k m s hk hs
  have hmul : 2 * m * j ≤ 2 * m * 4 := Nat.mul_le_mul_left (2 * m) hj
  have hmin : 14 * min k l ≤ 22 * m + 5 := by
    have h1 : min k l ≤ k := Nat.min_le_left _ _
    have h2 : min k l ≤ l := Nat.min_le_right _ _
    rcases hkl with h | h <;> omega
  have heZ : (7 : Int) * (s : Int) = 5 + 2 * (m : Int) * (j : Int) := by
    simpa [Int.natCast_mul, Int.natCast_add] using congrArg (fun z : Nat => (z : Int)) he
  have hsum : ∃ w : Int, 7 * ((l : Int) + (k : Int)) - 5 = 2 * (m : Int) * w := by
    rcases hkl with h | h
    · refine ⟨(j : Int), ?_⟩
      have hz : (k : Int) + (l : Int) = (s : Int) := by omega
      grind
    · refine ⟨(j : Int) + 7, ?_⟩
      have hz : (k : Int) + (l : Int) = (s : Int) + 2 * (m : Int) := by omega
      grind
  obtain ⟨w, hw⟩ := hsum
  have hd := polygonal_reflection_dvd l k m w hw
  by_cases h : k ≤ l
  · rw [Nat.min_eq_left h] at hmin
    exact ⟨k, hk, hmin, by simp⟩
  · rw [Nat.min_eq_right (by omega : l ≤ k)] at hmin
    exact ⟨l, hl, hmin, hd⟩

/-- A nonzero square residue of `m` modulo seven gives a reflection center. -/
theorem reflection_choice (m : Nat) (hm : 1 ≤ m)
    (hr : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) :
    ∃ j s : Nat, (j = 1 ∨ j = 2 ∨ j = 4) ∧ s < 2 * m ∧ 7 * s = 5 + 2 * m * j := by
  rcases hr with hr | hr | hr
  · exact ⟨1, (5 + 2 * m) / 7, Or.inl rfl, by omega, by omega⟩
  · exact ⟨4, (5 + 8 * m) / 7, Or.inr (Or.inr rfl), by omega, by omega⟩
  · exact ⟨2, (5 + 4 * m) / 7, Or.inr (Or.inl rfl), by omega, by omega⟩

/-- Every index below `2m` has a bounded representative of the same polygonal
residue if `m` is congruent to `1`, `2`, or `4` modulo seven. -/
theorem reflected_small_root (m k : Nat) (hm : 1 ≤ m) (hk : k < 2 * m)
    (hr : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) :
    ∃ l : Nat, l < 2 * m ∧ 14 * l ≤ 22 * m + 5 ∧
      (m : Int) ∣ (polygonal l : Int) - (polygonal k : Int) := by
  obtain ⟨j, s, hj, hs, he⟩ := reflection_choice m hm hr
  exact small_reflected_root k m s j hk hs (by omega) he

/-- Completing the square in the natural polygonal polynomial. -/
theorem polygonal_square (k : Nat) :
    56 * (polygonal k : Int) + 25 = (14 * (k : Int) - 5) ^ 2 := by
  have h := twice_polygonal_int k
  grind

/-- The parity of `14l - 5` improves the quadratic bound by a linear term. -/
theorem reflected_value_bound (m l : Nat) (hm : 1 ≤ m) (hl : 14 * l ≤ 22 * m + 5) :
    14 * polygonal l + 11 * m + 6 ≤ 121 * m ^ 2 := by
  have hlo : 0 ≤ (22 * (m : Int) - 1) + (14 * (l : Int) - 5) := by omega
  have hhi : 0 ≤ (22 * (m : Int) - 1) - (14 * (l : Int) - 5) := by omega
  have hprod := Int.mul_nonneg hlo hhi
  have hsq := polygonal_square l
  have hval : 14 * (polygonal l : Int) + 11 * (m : Int) + 6 ≤ 121 * (m : Int) ^ 2 := by
    grind
  apply Int.ofNat_le.mp
  simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hval

/-- A reflected index simultaneously satisfies the index and value bounds. -/
theorem reflected_root_with_value_bound (m k : Nat) (hm : 1 ≤ m) (hk : k < 2 * m)
    (hr : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) :
    ∃ l : Nat, l < 2 * m ∧ 14 * l ≤ 22 * m + 5 ∧
      14 * polygonal l + 11 * m + 6 ≤ 121 * m ^ 2 ∧
      (m : Int) ∣ (polygonal l : Int) - (polygonal k : Int) := by
  obtain ⟨l, hl, hs, hd⟩ := reflected_small_root m k hm hk hr
  exact ⟨l, hl, hs, reflected_value_bound m l hm hs, hd⟩

end OMA.W06Research.A373611
