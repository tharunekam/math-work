import PrimorialLower

/-! The starting integer is reconstructed from Hagedorn, Mathematics of Computation 78,
Table 4. The proofs check all 431 interior sites and both endpoints with kernel reduction. -/

namespace Fleet687.Hagedorn149

open Fleet687.PrimorialLower

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def left : ℕ := 748366707728672392396113760081652081586117199293130707139
def period : ℕ := 1492182350939279320058875736615841068547583863326864530410

private def divisors : Array ℕ := #[
  2, 3, 2, 97, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3,
  2, 31, 2, 7, 2, 3, 2, 59, 2, 61, 2, 3, 2, 11, 2, 5, 2, 3, 2, 47,
  2, 41, 2, 3, 2, 5, 2, 83, 2, 3, 2, 7, 2, 19, 2, 3, 2, 127, 2, 13,
  2, 3, 2, 29, 2, 5, 2, 3, 2, 43, 2, 89, 2, 3, 2, 5, 2, 11, 2, 3,
  2, 109, 2, 31, 2, 3, 2, 37, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11,
  2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 113, 2, 3, 2, 67, 2, 17,
  2, 3, 2, 41, 2, 5, 2, 3, 2, 19, 2, 101, 2, 3, 2, 5, 2, 13, 2, 3,
  2, 139, 2, 11, 2, 3, 2, 23, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 137,
  2, 37, 2, 3, 2, 5, 2, 19, 2, 3, 2, 79, 2, 53, 2, 3, 2, 7, 2, 29,
  2, 3, 2, 103, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 97, 2, 3,
  2, 73, 2, 107, 2, 3, 2, 31, 2, 11, 2, 3, 2, 83, 2, 5, 2, 3, 2, 7,
  2, 17, 2, 3, 2, 5, 2, 47, 2, 3, 2, 11, 2, 7, 2, 3, 2, 29, 2, 23,
  2, 3, 2, 19, 2, 5, 2, 3, 2, 89, 2, 67, 2, 3, 2, 5, 2, 71, 2, 3,
  2, 7, 2, 59, 2, 3, 2, 13, 2, 31, 2, 3, 2, 61, 2, 5, 2, 3, 2, 53,
  2, 19, 2, 3, 2, 5, 2, 41, 2, 3, 2, 149, 2, 13, 2, 3, 2, 11, 2, 109,
  2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2, 127, 2, 3, 2, 5, 2, 7, 2, 3,
  2, 47, 2, 17, 2, 3, 2, 43, 2, 79, 2, 3, 2, 101, 2, 5, 2, 3, 2, 113,
  2, 11, 2, 3, 2, 5, 2, 73, 2, 3, 2, 131, 2, 29, 2, 3, 2, 17, 2, 7,
  2, 3, 2, 11, 2, 5, 2, 3, 2, 41, 2, 13, 2, 3, 2, 5, 2, 23, 2, 3,
  2, 59, 2, 37, 2, 3, 2, 7, 2, 103, 2, 3, 2, 31, 2, 5, 2, 3, 2, 71,
  2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 29, 2, 43, 2, 3, 2, 107, 2, 139,
  2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2
]

private theorem checked : rowOK 149 431 left period divisors = true := by decide +kernel

theorem gap : period = primorial 149 ∧ left.Coprime period ∧
    (748366707728672392396113760081652081586117199293130707571 : ℕ) = left + 431 + 1 ∧
    (748366707728672392396113760081652081586117199293130707571 : ℕ).Coprime period ∧
    ∀ m : ℕ, left < m → m < 748366707728672392396113760081652081586117199293130707571 → ¬ m.Coprime period := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact interior_nonunits checked

theorem lower {x : ℕ} (cutoff : 149 ≤ x) : 431 ≤ Erdos687.Y x :=
  lower_of_row checked cutoff

#print axioms gap
#print axioms lower

end Fleet687.Hagedorn149
