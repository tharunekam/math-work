import UniformWidth
import Coarsen

namespace Erdos28.DigitProgram
open Erdos28.Rectangle

/-- Every length may have its own low-to-high digit program, transitions and
start state. Only the radix and the bound on intermediate state counts are
uniform. An asymptotic basis recognized in this sense has arbitrarily high
ordered sum multiplicity beyond every prescribed target cutoff. -/
theorem digitLanguage {B W : Nat} (radix : 2 ≤ B) (width : 0 < W) (A : Nat → Prop) (lo : Nat)
    (basis : ∀ s, lo ≤ s → ∃ x y, A x ∧ A y ∧ x+y=s)
    (programs : ∀ t : Nat, ∃ (p : Program) (start : Nat),
      layers p = t ∧ valid B p ∧
      (∀ x, x < B^(t+1) → A x → runs B W p start x) ∧
      (∀ x, runs B W p start x → A x)) :
    ∀ threshold cutoff : Nat, ∃ s, cutoff ≤ s ∧ threshold ≤ repCount A s := by
  apply frequently_of_no_cap
  let k := 2 * W^2
  have hk : 0 < k := Nat.mul_pos (by decide) (Nat.pow_pos width)
  have large : 2*W^2 ≤ B^k :=
    Nat.le_trans (Nat.le_of_lt (show k < 2^k from Nat.lt_two_pow_self)) (Nat.pow_le_pow_left radix k)
  apply no_uniform_cap width large A lo basis
  intro t
  let n := k*(t+1)-1
  have positive := Nat.mul_pos hk (show 0<t+1 by omega)
  have len : n+1 = k*(t+1) := by dsimp [n]; omega
  obtain ⟨p,start,hp,good,cover,sound⟩ := programs n
  obtain ⟨q,hq,valid_q,equiv⟩ := coarsen (W:=W) (by omega : 0<B) hk t p good
    (by rw [hp]; exact len)
  refine ⟨q,start,hq,valid_q,?_,?_⟩
  · intro x hx ha
    apply (equiv start x).2
    apply cover x _ ha
    simpa only [len, Nat.pow_mul] using hx
  · intro x h
    exact sound x ((equiv start x).1 h)

#print axioms digitLanguage
end Erdos28.DigitProgram
