import Mathlib

namespace FleetHelpers.OccupancySelectedClockFirstUnequalMatching

def swapFirstUnequal : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: xs =>
      if a = b then a :: b :: swapFirstUnequal xs else b :: a :: xs

def equalPairs : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => a = b ∧ equalPairs xs

theorem swap_involutive : ∀ w : List ℕ,
    swapFirstUnequal (swapFirstUnequal w) = w
  | [] => rfl
  | [a] => rfl
  | a :: b :: xs => by
      by_cases h : a = b
      · simp [swapFirstUnequal, h, swap_involutive xs]
      · simp [swapFirstUnequal, h, Ne.symm h]

theorem swap_perm : ∀ w : List ℕ, List.Perm (swapFirstUnequal w) w
  | [] => List.Perm.refl []
  | [a] => List.Perm.refl [a]
  | a :: b :: xs => by
      by_cases h : a = b
      · rw [swapFirstUnequal, if_pos h]
        exact List.Perm.cons a (List.Perm.cons b (swap_perm xs))
      · rw [swapFirstUnequal, if_neg h]
        first | exact List.Perm.swap a b xs | exact (List.Perm.swap a b xs).symm

theorem swap_fixed_iff : ∀ w : List ℕ,
    swapFirstUnequal w = w ↔ equalPairs w
  | [] => by simp [swapFirstUnequal, equalPairs]
  | [a] => by simp [swapFirstUnequal, equalPairs]
  | a :: b :: xs => by
      by_cases h : a = b
      · simp [swapFirstUnequal, equalPairs, h, swap_fixed_iff xs]
      · simp [swapFirstUnequal, equalPairs, h]

def equalMass : List ℚ → ℚ
  | [] => 0
  | a :: xs => a * (a - 1) + equalMass xs

def unequalMass : List ℚ → ℚ
  | [] => 0
  | a :: xs => a * xs.sum + unequalMass xs

theorem mass_identity (xs : List ℚ) :
    xs.sum * (xs.sum - 1) = equalMass xs + 2 * unequalMass xs := by
  induction xs with
  | nil => simp [equalMass, unequalMass]
  | cons a xs ih =>
      simp only [List.sum_cons, equalMass, unequalMass]
      calc
        (a + xs.sum) * (a + xs.sum - 1) =
            a * (a - 1) + 2 * a * xs.sum + xs.sum * (xs.sum - 1) := by ring
        _ = _ := by rw [ih]; ring

theorem exact_rank14_gap5_gain :
    (997680192473585119086325956582 : ℚ)/10^30 <
      997680192473585119087140832506/10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554031112847245986735464 : ℚ)/10^30 <
      999165554031112847246017959141/10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockFirstUnequalMatching
