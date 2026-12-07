import GroupedBasis
import RadixArithmetic

namespace Erdos28.DigitProgram
open Erdos28.Rectangle

theorem digitWidthPower {b W M : Nat} (hb : 0 < b) (hw : 0 < W)
    (p : Program) (good : valid b p) (start n : Nat) (len : layers p + 1 = n)
    (A : Nat → Prop) (lo : Nat)
    (basis : ∀ s, lo ≤ s → ∃ x y, A x ∧ A y ∧ x + y = s)
    (complete : ∀ x, x < b^n → A x → runs b W p start x)
    (cap : Bounded (runs b W p start) M) (big : 2*lo ≤ b^n)
    (k q extra e : Nat) (hk : 0 < k) (total : n+extra = k*(q+1))
    (saved : k*M.log2 + e ≤ n) :
    b^e ≤ 2^(M.log2+1)*M*(W^q)^2 := by
  exact boundAfterGrouping hb big (groupedBasisBound hb hw p good start n len A lo basis complete cap k q extra hk total) saved

#print axioms digitWidthPower
end Erdos28.DigitProgram
