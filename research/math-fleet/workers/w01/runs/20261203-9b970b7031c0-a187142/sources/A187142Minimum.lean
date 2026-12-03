import OMAReductions.R_oeis_a187142_R1

namespace A187142Minimum

/-- Distinct counts through radicand 919. Index zero is unused. -/
def countTable : Array ℕ :=
  #[
    0, 1, 2, 2, 1, 2, 2, 3, 3, 1, 2, 2, 3, 3, 4, 3, 1, 2, 2, 5, 3, 4, 4, 4, 3, 1, 2, 2, 4, 4, 3, 4,
    3, 4, 4, 3, 1, 2, 2, 3, 3, 3, 3, 5, 4, 4, 5, 4, 3, 1, 2, 2, 5, 4, 5, 3, 3, 4, 3, 4, 4, 6, 4, 3,
    1, 2, 2, 6, 3, 5, 4, 5, 3, 4, 3, 3, 6, 5, 4, 4, 3, 1, 2, 2, 3, 4, 5, 3, 4, 4, 3, 4, 5, 5, 7, 4,
    4, 4, 4, 3, 1, 2, 2, 6, 3, 3, 5, 5, 5, 7, 3, 4, 4, 4, 4, 4, 6, 5, 6, 4, 3, 1, 2, 2, 7, 4, 4, 6,
    4, 6, 3, 4, 3, 6, 6, 3, 3, 4, 4, 6, 4, 4, 4, 3, 1, 2, 2, 3, 3, 6, 3, 8, 3, 4, 5, 4, 3, 6, 4, 4,
    4, 5, 4, 7, 5, 5, 7, 4, 3, 1, 2, 2, 7, 4, 4, 5, 4, 5, 5, 6, 3, 7, 3, 4, 5, 3, 5, 4, 5, 4, 5, 6,
    4, 6, 4, 3, 1, 2, 2, 8, 3, 6, 5, 3, 5, 6, 5, 4, 4, 5, 3, 9, 5, 6, 8, 3, 5, 6, 4, 4, 4, 5, 4, 4,
    3, 1, 2, 2, 3, 4, 3, 3, 5, 4, 5, 3, 7, 6, 5, 6, 3, 6, 5, 5, 7, 5, 6, 5, 4, 6, 5, 5, 4, 7, 4, 3,
    1, 2, 2, 7, 3, 7, 6, 5, 3, 5, 4, 5, 7, 3, 5, 8, 3, 4, 4, 4, 4, 8, 4, 4, 4, 6, 5, 7, 8, 5, 6, 4,
    3, 1, 2, 2, 7, 4, 5, 7, 5, 6, 6, 4, 4, 9, 6, 4, 5, 4, 3, 6, 4, 8, 6, 6, 3, 7, 4, 4, 6, 6, 4, 7,
    4, 4, 4, 3, 1, 2, 2, 3, 3, 6, 3, 9, 5, 3, 8, 3, 3, 7, 4, 5, 6, 6, 3, 7, 5, 5, 3, 6, 4, 5, 4, 5,
    6, 5, 5, 6, 6, 5, 8, 4, 3, 1, 2, 2, 7, 4, 6, 7, 4, 7, 3, 5, 5, 4, 5, 5, 6, 3, 6, 9, 3, 4, 8, 4,
    5, 5, 5, 4, 8, 4, 4, 5, 4, 6, 6, 4, 4, 8, 4, 3, 1, 2, 2, 6, 3, 3, 7, 5, 3, 7, 3, 5, 8, 6, 5, 7,
    5, 7, 4, 7, 3, 9, 6, 5, 7, 3, 6, 3, 7, 6, 7, 8, 4, 7, 4, 4, 10, 5, 4, 4, 3, 1, 2, 2, 3, 4, 7, 3,
    3, 6, 5, 5, 6, 6, 10, 3, 5, 8, 3, 5, 7, 6, 3, 9, 4, 5, 7, 4, 4, 5, 5, 7, 6, 4, 6, 6, 6, 8, 10, 6,
    4, 5, 4, 3, 1, 2, 2, 10, 3, 8, 6, 9, 5, 6, 5, 3, 6, 6, 4, 5, 6, 9, 7, 5, 4, 4, 3, 4, 9, 7, 4, 7,
    6, 6, 4, 5, 5, 8, 5, 6, 5, 7, 5, 9, 7, 5, 10, 4, 3, 1, 2, 2, 6, 4, 6, 7, 6, 7, 5, 4, 5, 10, 5, 5,
    4, 5, 4, 8, 7, 8, 6, 5, 3, 9, 5, 4, 9, 3, 4, 6, 3, 5, 7, 4, 4, 7, 6, 5, 4, 7, 4, 10, 4, 4, 4, 3,
    1, 2, 2, 3, 3, 8, 3, 7, 3, 6, 6, 6, 3, 10, 5, 6, 3, 5, 5, 5, 7, 8, 6, 9, 3, 8, 4, 5, 11, 6, 6, 8,
    4, 6, 6, 5, 5, 9, 7, 4, 5, 7, 5, 11, 4, 5, 7, 4, 3, 1, 2, 2, 9, 4, 3, 9, 4, 7, 9, 3, 6, 9, 6, 6,
    7, 7, 5, 8, 5, 6, 3, 6, 5, 9, 3, 4, 9, 7, 6, 8, 4, 6, 4, 4, 5, 10, 7, 4, 6, 5, 6, 8, 6, 10, 6, 5,
    4, 8, 4, 3, 1, 2, 2, 8, 3, 9, 6, 8, 5, 7, 8, 6, 8, 3, 5, 11, 6, 6, 11, 6, 4, 3, 4, 6, 6, 4, 3, 5,
    5, 6, 4, 5, 4, 7, 4, 3, 5, 6, 4, 5, 10, 7, 9, 8, 4, 9, 6, 4, 10, 5, 4, 4, 3, 1, 2, 2, 3, 4, 6, 3,
    5, 8, 3, 10, 5, 6, 7, 5, 4, 7, 6, 3, 7, 8, 6, 11, 4, 9, 5, 4, 3, 5, 7, 4, 5, 4, 4, 6, 10, 5, 10, 5,
    5, 9, 4, 6, 9, 6, 5, 7, 4, 4, 7, 6, 4, 6, 4, 3, 1, 2, 2, 8, 3, 9, 8, 3, 3, 4, 4, 4, 11, 6, 3, 4,
    5, 9, 6, 5, 6, 7, 7, 7, 6, 8, 6, 11, 3, 4, 8, 6, 4, 4, 3, 3, 5, 7, 4, 11, 5, 5, 8, 6, 5, 6, 6, 6,
    6, 7, 6, 7, 5, 5, 8, 4, 3, 1, 2, 2, 12, 4, 5, 7, 4, 9, 4, 7, 6, 8, 5, 4, 8, 5, 4, 11, 4, 6, 11, 7,
    6, 6, 5, 4, 5, 9, 3, 6, 5, 6, 5, 5, 5, 5, 6, 7, 3, 8, 6, 11, 4, 4, 12, 5, 4, 11, 4, 4, 6, 7, 4, 4,
    4, 4, 4, 3, 1, 2, 2, 3, 3, 3, 3, 10, 5, 5, 3, 9, 3, 8, 4, 3, 5, 7, 6, 13
  ]

def count (k : ℕ) : ℕ := countTable[k]?.getD 0

def firstWithCount (n : ℕ) : ℕ :=
  (#[0, 1, 2, 7, 14, 19, 61, 94, 151, 211, 436, 604, 844, 919] : Array ℕ)[n]?.getD 0

def primePart (n : ℕ) : ℕ :=
  (#[0, 0, 2, 7, 7, 19, 61, 47, 151, 211, 109, 151, 211, 919] : Array ℕ)[n]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lower_bounds : ∀ k : Fin 920, firstWithCount (count k.val) ≤ k.val := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem table_spec : ∀ n : Fin 14, 2 ≤ n.val →
    0 < firstWithCount n.val ∧ firstWithCount n.val ≤ 919 ∧
    count (firstWithCount n.val) = n.val ∧
    (primePart n.val).Prime ∧
    (firstWithCount n.val = primePart n.val ∨
     firstWithCount n.val = 2 * primePart n.val ∨
     firstWithCount n.val = 4 * primePart n.val) := by
  decide +kernel

/-- A bounded list of exact continued-fraction counts determines these infima in all of ℕ. -/
theorem finish
    (cards : ∀ k : ℕ, 1 ≤ k → k ≤ 919 → (OMA.S_oeis_a187142.cfTerms k).ncard = count k) :
    OMA.R_oeis_a187142_R1.H1 := by
  intro n hn hlo
  obtain ⟨hpos, hbound, hhit, hp, hform⟩ :=
    table_spec ⟨n, by omega⟩ hn
  have hmin : OMA.S_oeis_a187142.a n = firstWithCount n := by
    unfold OMA.S_oeis_a187142.a
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨hpos, (cards _ hpos hbound).trans hhit⟩
    · intro k hk
      obtain ⟨hkpos, hkcount⟩ := hk
      by_contra! hlt
      have heq : count k = n := (cards k hkpos (by omega)).symm.trans hkcount
      have hle := lower_bounds ⟨k, by omega⟩
      exact (not_lt_of_ge (by simpa only [heq] using hle)) hlt
  exact ⟨primePart n, hp, by simpa only [hmin] using hform⟩

end A187142Minimum
