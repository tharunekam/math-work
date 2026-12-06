import RemainingCases
import NormalizeOrigin

namespace Erdos142Interval90.CertifiedContiguous
open FourTermInterval Erdos142Interval90.OriginNormalization

theorem upper40_of_origin_cases (twentyOne : OriginCase 21) (twentyTwo : OriginCase 22) :
    ∀ selection : Nat → Bool, Free selection 90 → count selection 0 90 ≤ 40 := by
  have dense := OriginNormalization.upper_of_origin_cases
    (fun _ free large => ((exact_density free).1 large).1) twentyOne twentyTwo
  exact upper40_of_two
    (fun selection free population => dense selection free (by omega))
    (fun selection free population => dense selection free (by omega))

theorem upper40_iff_origin_cases :
    (∀ selection : Nat → Bool, Free selection 90 → count selection 0 90 ≤ 40) ↔
      OriginCase 21 ∧ OriginCase 22 := by
  constructor
  · intro bound
    exact ⟨fun selection free _ _ => bound selection free,
      fun selection free _ _ => bound selection free⟩
  · rintro ⟨twentyOne, twentyTwo⟩
    exact upper40_of_origin_cases twentyOne twentyTwo

end Erdos142Interval90.CertifiedContiguous
