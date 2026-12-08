import MultiSectorGrowth
import MultiSectorGrowthTable
import MultiSectorMinimum

/-! Sharp larger sector counts for the level-18 interval. -/
namespace MultiSectorGrowthSharp
set_option exponentiation.threshold 5000
set_option maxHeartbeats 3000000
open MultiSectorLinear (num den)
open MultiSectorGrowthTable (target targetWidth increments)
open MultiSectorMinimum (Admissible deficit width)

/-- The cap remains satisfied on moving 702 units in deficit and 4021
in width. The ratio 2^4021 / 53^702 is strictly below one. -/
private theorem advance {d b : Nat} (hc : den*2^b < num*53^d) (s : Nat) :
    den*2^(b+4021*s) < num*53^(d+702*s) := by
  have step : 2^4021 ≤ 53^702 := by decide +kernel
  have pos : 0 < (2^4021)^s := Nat.pow_pos (Nat.pow_pos (by decide))
  simp only [Nat.pow_add,Nat.pow_mul,← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc pos)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step s))

private theorem length_le_sum (ws : List Nat) (h : ∀ w ∈ ws, 0 < w) : ws.length ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    simp only [List.sum_cons, List.length_cons]
    omega

/-- The preceding lattice point fails the strict cap. Together with the
weight bound, this excludes every tuple of smaller total deficit. -/
theorem lower (xs : List (Nat × Nat)) (lo : 17 ≤ xs.length) (hi : xs.length ≤ 57)
    (adm : Admissible xs) : target xs.length ≤ deficit xs := by
  let r := xs.length
  let d := deficit xs
  let b := width xs
  change target r ≤ d
  by_cases good : target r ≤ d
  · exact good
  obtain ⟨_, hm, hv, limit, prev, _⟩ := MultiSectorGrowthTable.bounds r lo hi
  obtain ⟨ws, len, hpos, he, _⟩ := MultiSectorResidues.decompose xs
    (fun x hx => MultiSectorLinear.weight_pos (adm.1 x hx))
  change ws.sum + 4021*d = 702*b at he
  change ws.length = r at len
  have size := length_le_sum ws hpos
  have growth := MultiSectorGrowth.weight_growth (d:=d) (b:=b) adm.2
  have hweight : ws.sum = r := by omega
  rw [hweight] at he
  have target_eq : r+4021*target r = 702*targetWidth r := by
    simp only [target, targetWidth]
    omega
  have same := (MultiSectorResidues.residue he).symm.trans (MultiSectorResidues.residue target_eq)
  let s := (target r)/702 - d/702 - 1
  have ed : d+702*s = target r-702 := by dsimp [s]; omega
  have eb : b+4021*s = targetWidth r-4021 := by omega
  have contradict := advance (b:=b) (d:=d) adm.2 s
  rw [ed, eb] at contradict
  exact False.elim (Nat.not_lt_of_ge prev contradict)

/-- At 58 or more sectors the joint gap can hold only at or above the
level. The individual lower bounds need only be known below that level. -/
theorem level18_saturation (xs : List (Nat × Nat)) (lo : 58 ≤ xs.length)
    (hpos : deficit xs < 2^18 → ∀ x ∈ xs, 53^x.1 < 2^x.2)
    (hc : den*2^(width xs) < num*53^(deficit xs)) : 2^18 ≤ deficit xs := by
  have h := MultiSectorGrowth.conditional_growth xs (2^18) hpos hc
  change min (2^18) (6285*xs.length+1-6285*16) ≤ deficit xs at h
  omega

end MultiSectorGrowthSharp
