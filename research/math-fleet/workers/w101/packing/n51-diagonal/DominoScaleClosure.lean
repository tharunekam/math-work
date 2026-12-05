import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-! Integer dilates of the 36 square inventories in `domino-windmill-64.json`.
Dividing out common scale factors leaves the 30 templates below. Each entry
stores its largest domino scale and its complete list of scales. -/

namespace W101DominoScaleClosure

abbrev Template := ℕ × List ℕ

def templates : List Template := [
  (20, [1, 2, 4, 5, 6, 8, 11, 14, 17, 20]),
  (47, [1, 2, 4, 5, 6, 8, 10, 11, 14, 17, 20, 21, 24, 26, 31, 37, 42, 47]),
  (56, [1, 2, 5, 6, 11, 14, 17, 24, 28, 32, 40, 48, 52, 56]),
  (13, [1, 2, 3, 5, 6, 7, 8, 10, 11, 13]),
  (40, [1, 2, 4, 5, 6, 8, 11, 12, 14, 16, 17, 24, 28, 36, 40]),
  (63, [2, 4, 6, 10, 12, 14, 16, 17, 20, 26, 29, 34, 46, 51, 63]),
  (50, [1, 2, 4, 5, 6, 10, 11, 16, 17, 20, 24, 26, 50]),
  (54, [1, 2, 4, 6, 7, 8, 12, 14, 15, 16, 18, 19, 20, 24, 25, 27, 35, 36, 43, 44, 50, 52, 54]),
  (55, [1, 2, 4, 6, 7, 8, 12, 14, 15, 16, 20, 24, 25, 27, 30, 31, 35, 36, 44, 46, 48, 54, 55]),
  (60, [2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 20, 22, 24, 26, 27, 28, 29, 30, 32, 34, 36, 42, 44, 46, 48, 60]),
  (64, [1, 2, 4, 5, 6, 7, 8, 12, 13, 14, 15, 21, 28, 30, 32, 45, 51, 64]),
  (22, [2, 3, 7, 8, 10, 12, 13, 16, 17, 22]),
  (36, [4, 6, 7, 8, 10, 12, 14, 15, 16, 17, 24, 25, 36]),
  (50, [3, 4, 5, 6, 8, 10, 12, 13, 15, 20, 26, 28, 38, 40, 50]),
  (50, [3, 5, 7, 8, 10, 13, 16, 23, 30, 32, 35, 40, 50]),
  (58, [2, 3, 4, 5, 6, 7, 10, 11, 14, 17, 23, 28, 32, 34, 35, 45, 58]),
  (63, [1, 2, 3, 5, 7, 8, 10, 13, 17, 34, 40, 46, 57, 63]),
  (54, [1, 2, 5, 6, 8, 10, 11, 12, 15, 24, 30, 36, 48, 54]),
  (64, [8, 10, 18, 20, 21, 24, 31, 32, 36, 40, 42, 45, 48, 55, 64]),
  (54, [4, 6, 7, 8, 12, 13, 14, 16, 20, 23, 24, 26, 30, 32, 43, 54]),
  (57, [2, 3, 4, 9, 10, 16, 18, 20, 22, 45, 48, 54, 57]),
  (55, [1, 2, 5, 6, 7, 11, 13, 14, 15, 19, 22, 25, 26, 27, 35, 41, 42, 48, 50, 55]),
  (63, [1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 22, 25, 27, 30, 31, 37, 45, 54, 63]),
  (58, [3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 18, 19, 20, 24, 29, 36, 40, 45, 50, 52, 55, 58]),
  (58, [1, 4, 5, 8, 9, 10, 12, 14, 18, 19, 20, 23, 24, 28, 30, 38, 46, 55, 58]),
  (64, [4, 5, 7, 10, 15, 16, 17, 24, 32, 40, 44, 56, 60, 64]),
  (64, [1, 2, 5, 6, 10, 11, 14, 17, 18, 20, 21, 24, 28, 31, 32, 36, 42, 45, 52, 55, 56, 64]),
  (64, [4, 5, 7, 8, 10, 12, 15, 16, 17, 24, 32, 36, 44, 52, 64]),
  (56, [2, 4, 6, 7, 9, 10, 12, 14, 16, 18, 20, 22, 24, 28, 30, 33, 35, 56]),
  (60, [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 24, 28, 29, 44, 45, 48, 52, 54, 58, 60])]

/-- Every scaled board in the catalogue whose indices fit in the prefix misses `p`. -/
def Misses (m p : ℕ) : Prop :=
  ∀ b ∈ templates, ∀ t : ℕ, t * b.1 ≤ m → ∀ k ∈ b.2, t * k ≠ p

/-- Check only multipliers at most `p`. Larger multipliers cannot hit positive `p`. -/
private def missingAt (m p : ℕ) : Bool :=
  templates.all fun b => (List.range (p + 1)).all fun t =>
    b.2.all fun k => decide (t * k ≠ p ∨ m < t * b.1)

private theorem misses_of_check {m u p : ℕ} (hm : m ≤ u) (hp : 0 < p)
    (checked : missingAt u p = true) : Misses m p := by
  intro b hb t hfit k hk hit
  have hkpos : 1 ≤ k := by
    by_contra! hn
    have hz : k = 0 := by omega
    rw [hz, Nat.mul_zero] at hit
    omega
  have htle : t ≤ p := calc
    t = t * 1 := by simp
    _ ≤ t * k := Nat.mul_le_mul_left t hkpos
    _ = p := hit
  have h1 := (List.all_eq_true.mp checked) b hb
  have h2 := (List.all_eq_true.mp h1) t (List.mem_range.mpr (by omega))
  have h3 := (List.all_eq_true.mp h2) k hk
  have bad : t * k ≠ p ∨ u < t * b.1 := of_decide_eq_true h3
  rcases bad with hne | hgt
  · exact hne hit
  · omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem small_checks :
    missingAt 12 1 = true ∧ missingAt 19 4 = true ∧ missingAt 38 9 = true ∧
    missingAt 53 19 = true ∧ missingAt 57 29 = true ∧ missingAt 90 49 = true ∧
    missingAt 127 53 = true := by decide

private theorem bounds : templates.all (fun b =>
    decide (2 ≤ b.1 ∧ b.1 ≤ 64) && b.2.all fun k => decide (k ≤ 64)) = true := by decide

/-- Given any set of integer dilates whose largest primitive scale is at most `A`,
Bertrand's theorem supplies an index exceeding half the prefix. A prime can only
be a multiple of a template entry by using either the prime itself or multiplier
equal to the prime. -/
theorem prime_gap {A m : ℕ} (ha : 1 ≤ A) (hm : 2 * A ≤ m) :
    ∃ p : ℕ, 0 < p ∧ p ≤ m ∧
      ∀ K k t : ℕ, 2 ≤ K → k ≤ A → t * K ≤ m → t * k ≠ p := by
  obtain ⟨p, hprime, hbig, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  refine ⟨p, hprime.pos, by omega, ?_⟩
  intro K k t hK hk hfit hit
  have hd : k ∣ p := ⟨t, by simpa [Nat.mul_comm] using hit.symm⟩
  rcases (Nat.dvd_prime hprime).mp hd with hk1 | hkeq
  · subst k
    have ht : t = p := by simpa using hit
    have h2 : t * 2 ≤ m := (Nat.mul_le_mul_left t hK).trans hfit
    omega
  · omega

/-- No positive prefix of domino scales is covered by any combination of
positive integer dilates of the 36 archived squares. Other templates are allowed
in the original oblong problem. -/
theorem missing_for_every_prefix {m : ℕ} (hm : 0 < m) :
    ∃ p : ℕ, 0 < p ∧ p ≤ m ∧ Misses m p := by
  obtain ⟨c1,c2,c3,c4,c5,c6,c7⟩ := small_checks
  by_cases h1 : m ≤ 12
  · exact ⟨1, by omega, by omega, misses_of_check h1 (by omega) c1⟩
  by_cases h2 : m ≤ 19
  · exact ⟨4, by omega, by omega, misses_of_check h2 (by omega) c2⟩
  by_cases h3 : m ≤ 38
  · exact ⟨9, by omega, by omega, misses_of_check h3 (by omega) c3⟩
  by_cases h4 : m ≤ 53
  · exact ⟨19, by omega, by omega, misses_of_check h4 (by omega) c4⟩
  by_cases h5 : m ≤ 57
  · exact ⟨29, by omega, by omega, misses_of_check h5 (by omega) c5⟩
  by_cases h6 : m ≤ 90
  · exact ⟨49, by omega, by omega, misses_of_check h6 (by omega) c6⟩
  by_cases h7 : m ≤ 127
  · exact ⟨53, by omega, by omega, misses_of_check h7 (by omega) c7⟩
  obtain ⟨p, hp, hle, miss⟩ := prime_gap (A := 64) (m := m) (by omega) (by omega)
  refine ⟨p, hp, hle, ?_⟩
  intro b hb t hfit k hk
  have good := (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp bounds) b hb))
  have hB : 2 ≤ b.1 ∧ b.1 ≤ 64 := of_decide_eq_true good.1
  have hk64 : k ≤ 64 := of_decide_eq_true ((List.all_eq_true.mp good.2) k hk)
  exact miss b.1 k t hB.1 hk64 hfit

#print axioms W101DominoScaleClosure.prime_gap
#print axioms W101DominoScaleClosure.missing_for_every_prefix
end W101DominoScaleClosure
