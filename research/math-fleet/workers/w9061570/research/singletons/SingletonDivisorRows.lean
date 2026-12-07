prelude
import Init.Data.Fin.Lemmas
import Init.Data.Nat.Dvd
import Init.Omega

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace OeisA67599Research

structure SingletonDivisorRow where
  prefixProduct : Nat
  prefixCode : Nat
  digits : Nat
  divisor : Nat
  deriving Inhabited

/-- The nine candidate quotients and their independently checked large divisors. -/
def singletonDivisorRow (i : Fin 9) : SingletonDivisorRow :=
  ([
    ⟨2187, 37, 40656, 31823497⟩,
    ⟨2401, 74, 46901, 68909927⟩,
    ⟨2401, 74, 48095, 72035869⟩,
    ⟨2187, 37, 48096, 69608083⟩,
    ⟨2187, 37, 49026, 30600853⟩,
    ⟨2401, 74, 77945, 82396973⟩,
    ⟨9697639, 755771, 84926, 79780973⟩,
    ⟨2401, 74, 89885, 37389263⟩,
    ⟨2401, 74, 98840, 111032881⟩ ] : List SingletonDivisorRow)[i.val]!

def singletonDivisorCandidate (r : SingletonDivisorRow) : Nat :=
  (10 * r.prefixCode * 10 ^ r.digits + 1) / (r.prefixProduct - 10)

/-- Every tabulated quotient is an exact integer of its specified width and
admits the displayed nontrivial proper divisor. -/
theorem singleton_large_proper_divisors :
    ∀ i : Fin 9, let r := singletonDivisorRow i
      let q := singletonDivisorCandidate r
      (r.prefixProduct - 10) * q = 10 * r.prefixCode * 10 ^ r.digits + 1 ∧
      10 ^ (r.digits - 1) ≤ q ∧ q < 10 ^ r.digits ∧
      1 < r.divisor ∧ r.divisor < q ∧ r.divisor ∣ q := by
  decide +kernel

end OeisA67599Research
