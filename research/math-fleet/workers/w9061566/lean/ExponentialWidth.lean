import DigitGrowth

namespace Erdos28.DigitProgram
open Erdos28.Rectangle

/-- A bounded representation count forces exponential width at each sufficiently
large original digit length, including lengths with a short final group.
The two explicit lower bounds on n and b^n are the only size assumptions. -/
theorem exponentialWidth {b W M : Nat} (hb : 2 ≤ b) (hw : 0 < W)
    (p : Program) (good : valid b p) (start n : Nat) (len : layers p + 1 = n)
    (A : Nat → Prop) (lo : Nat)
    (basis : ∀ s, lo ≤ s → ∃ x y, A x ∧ A y ∧ x + y = s)
    (complete : ∀ x, x < b^n → A x → runs b W p start x)
    (cap : Bounded (runs b W p start) M)
    (big : 2*lo ≤ b^n) (enough : M.log2 ≤ n/(M.log2+2)) :
    b^(n/(M.log2+2)) ≤ 2^(M.log2+1)*M*(W^(M.log2+1))^2 := by
  let s := M.log2
  let g := s+2
  let k := n/g
  let r := n%g
  have decomp : r+g*k = n := Nat.mod_add_div n g
  have remLt : r < g := Nat.mod_lt n (by dsimp [g]; omega)
  have total : n+(g-r)=(k+1)*(s+1+1) := by
    change n+(g-r)=(k+1)*g
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k g]
    omega
  have saved : (k+1)*s+k ≤ n := by
    have split : r+(s*k+2*k)=n := by simpa only [g,Nat.add_mul] using decomp
    change s ≤ k at enough
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k s]
    omega
  exact digitWidthPower (b := b) (W := W) (M := M) (by omega : 0 < b) hw p good start n len A lo basis complete cap big
    (k+1) (s+1) (g-r) k (Nat.zero_lt_succ k) total saved

#print axioms exponentialWidth
end Erdos28.DigitProgram
