prelude
import Init.Omega
import Init.Data.Int.Lemmas
import Init.Data.List.Basic

namespace FleetHelpers.HoleIsolateArithmetic

def signedSum : List Int → Int
  | [] => 0
  | a :: xs => a + signedSum xs

def countBelow (bound : Int) : List Int → Nat
  | [] => 0
  | a :: xs => (if a < bound then 1 else 0) + countBelow bound xs

/-- A bound on the total deficit bounds the number of strict inequalities. -/
theorem strict_count (xs : List Int) (bound : Int)
    (cap : ∀ x, List.Mem x xs → x ≤ bound) :
    signedSum xs + (countBelow bound xs : Int) ≤ (xs.length : Int) * bound := by
  induction xs with
  | nil => simp only [signedSum, countBelow, List.length_nil]; omega
  | cons a xs ih =>
    have ha := cap a (List.Mem.head _)
    have ht := ih (fun x hx => cap x (List.Mem.tail _ hx))
    simp only [signedSum, countBelow, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    by_cases h : a < bound
    · simp only [if_pos h, Int.natCast_one]
      have step : a + 1 ≤ bound := by omega
      have mul : ((xs.length : Int) + 1) * bound =
          (xs.length : Int) * bound + bound := by
        rw [Int.add_mul, Int.one_mul]
      rw [mul]
      omega
    · simp only [if_neg h]
      have mul : ((xs.length : Int) + 1) * bound =
          (xs.length : Int) * bound + bound := by
        rw [Int.add_mul, Int.one_mul]
      rw [mul]
      omega

theorem strict_count_from_deficit (xs : List Int) (bound budget : Int)
    (cap : ∀ x, List.Mem x xs → x ≤ bound)
    (deficit : (xs.length : Int) * bound - signedSum xs ≤ budget) :
    (countBelow bound xs : Int) ≤ budget := by
  have h := strict_count xs bound cap
  omega

/-- All deletions have score at most 124, with a two-unit deficit at score 161. -/
theorem thirteen_tight_deletions (xs : List Int)
    (size : xs.length = 13) (total : signedSum xs = 1610)
    (cap : ∀ x, List.Mem x xs → x ≤ 124) :
    countBelow 124 xs ≤ 2 := by
  have h := strict_count xs 124 cap
  rw [size, total] at h
  omega

/-- Ordinary deletion averaging forces at least four hole-isolated points. -/
theorem minimum_isolates (isolated : Nat) (size : isolated ≤ 14)
    (total : 2398 ≤ isolated * 172 + (14 - isolated) * 171) :
    4 ≤ isolated := by omega

theorem heavy_deletion
    (edges holes degree incident : Int)
    (he : edges = 218) (hh : holes = 17)
    (hd : degree = 47) (hi : incident = 7) :
    edges - degree = 171 ∧ holes - incident = 10 ∧
    (edges - degree) - (holes - incident) = 161 := by omega

theorem tight_delete_hole_isolate (edges holes : Int)
    (signed : edges - holes = 124) (h : holes = 10) :
    edges = 134 := by omega

/-- A high point has only one mixed hole incidence after its nine forced deficits. -/
theorem high_mixed_incidence (ordinary holes lowDeficit rest : Nat)
    (mixedDeficit : lowDeficit = 81 + holes - ordinary)
    (ordinaryBound : ordinary ≤ 72)
    (budget : lowDeficit + rest = 10) :
    holes ≤ 1 := by omega

theorem supported_hole_partition (low mixed high : Nat)
    (first : 3 * low + mixed = 18)
    (second : 3 * high + 2 * mixed = 42)
    (limit : mixed ≤ 3) :
    (low = 6 ∧ mixed = 0 ∧ high = 14) ∨
    (low = 5 ∧ mixed = 3 ∧ high = 12) := by omega

/-- The twelve-point signed envelope forces an ordinary triple. -/
theorem forced_ordinary (weight : Int)
    (range : weight ≤ 1) (cap : 125 - weight ≤ 124) :
    weight = 1 := by omega

theorem no_perfect_high_matching (lowEdges highEdges : Nat)
    (partition : lowEdges + highEdges = 56)
    (lowCap : lowEdges ≤ 54) (emptyHigh : highEdges = 0) : False := by omega

/-- The mixed degree identities determine the stratum with one high point. -/
theorem one_high_stratum (e₀ e₁ e₂ e₃ m : Int)
    (size : e₀ + e₁ + e₂ + e₃ = 272)
    (mixed : e₁ + e₂ = 213 + m)
    (highDegree : e₁ + 2 * e₂ + 3 * e₃ = 330)
    (lowCap : e₀ ≤ 54) :
    e₃ ≥ 5 - m ∧ e₁ ≥ 111 - m := by omega

theorem no_spare_deficit_matching (m e : Nat)
    (matching : m ≤ 3)
    (lower : 111 ≤ e + m)
    (upper : e ≤ 36 * (if m = 0 then 1 else 2) + 8 * (6 - 2 * m)) :
    False := by
  by_cases h : m = 0
  · simp only [if_pos h] at upper
    omega
  · simp only [if_neg h] at upper
    omega

end FleetHelpers.HoleIsolateArithmetic

#print axioms FleetHelpers.HoleIsolateArithmetic.strict_count
#print axioms FleetHelpers.HoleIsolateArithmetic.thirteen_tight_deletions
#print axioms FleetHelpers.HoleIsolateArithmetic.minimum_isolates
#print axioms FleetHelpers.HoleIsolateArithmetic.high_mixed_incidence
#print axioms FleetHelpers.HoleIsolateArithmetic.supported_hole_partition
#print axioms FleetHelpers.HoleIsolateArithmetic.one_high_stratum
#print axioms FleetHelpers.HoleIsolateArithmetic.no_spare_deficit_matching
