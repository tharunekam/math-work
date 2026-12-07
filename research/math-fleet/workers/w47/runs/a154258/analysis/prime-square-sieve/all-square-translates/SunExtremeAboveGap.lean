module
prelude
public import SunAllMenuOrigin
public import CertifiedMenuRow

@[expose] public section
namespace SunA154258.BelowDistance
open FiniteUpper MenuDictionary

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private theorem consecutive_shifts : offsets.toList.all (fun h => decide (h≤2625434 ∨ 2671802≤h))=true := by
  decide +kernel

/-- The two offsets are consecutive among all eligible Fibonacci shifts. This
bound applies even when the summand above the square is allowed to be composite. -/
theorem above_lower (p i j : Nat) (hi : 1<i) (hj : 1<j)
    (par : value i%2=1 ∨ value j%2=1)
    (sum : p+value i+(value j)^2=3889271798931) (above : 3889269127129<p) :
    3889269173497≤p := by
  obtain ⟨k,small,eq⟩ := origin_lookup i j hi hj par (by omega)
  have size : offsets.size=433 := by decide +kernel
  have lt : k<offsets.size := by omega
  have known := List.all_eq_true.mp consecutive_shifts offsets[k] (Array.getElem_mem_toList lt)
  have off : offset k = offsets[k] := by
    exact congrArg (fun z : Option Nat => z.getD 0) (Array.getElem?_eq_getElem lt)
  rw [off] at eq
  have sides : offsets[k]≤2625434 ∨ 2671802≤offsets[k] := of_decide_eq_true known
  omega

theorem extremal_root_is_prime : PrimeSquareGap.Prime 1972123 := by
  apply BatchTrial.prime_of_product (P:=1972123) (limit:=2050) (Nat.dvd_refl _) (by decide) (by decide)
  exact CertifiedMenuRow.excluded_from_inverse 1972123 1252109 _ 11 rfl (by decide +kernel)

theorem original_offset : 1972123^2+value 26+(value 17)^2=3889271798931 ∧
    (value 26%2=1 ∨ value 17%2=1) := by decide +kernel

#print axioms above_lower
#print axioms extremal_root_is_prime
#print axioms original_offset
end SunA154258.BelowDistance
