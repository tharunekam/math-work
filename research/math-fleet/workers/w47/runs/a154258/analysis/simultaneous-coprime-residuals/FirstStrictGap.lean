module

prelude
public import CoreFiniteDuality
public import CoreFirstGap
public import CoreBeforeGap
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem gap_at_443_iff (m : Nat) : StrictGap 443 m ↔ m=14 := by
  constructor
  · rintro ⟨free,notPacked⟩
    rcases Classical.em (m<14) with small|small
    · exact False.elim (notPacked ⟨402,packing_down (show m+1≤14 by omega) Gap443.packing_realized⟩)
    · rcases Classical.em (15≤m) with large|large
      · exact False.elim (Gap443.fifteen_hit (avoids_down large free))
      · omega
  · rintro rfl
    refine ⟨Gap443.avoids_fourteen,?_⟩
    rintro ⟨b,p⟩
    have bound := Gap443.packing_bound p
    omega

theorem first_strict_gap :
    (∀ n, n<443 → ∀ m, ¬StrictGap n m) ∧ (∀ m, StrictGap 443 m ↔ m=14) := by
  refine ⟨?_,gap_at_443_iff⟩
  intro n small m
  obtain ⟨k,b,p,dual⟩ := BeforeGap.agreement_before_443 n small
  exact no_gap_of_equal_witnesses p dual m

#print axioms first_strict_gap
end A154258.ResidueCertificate.Core
