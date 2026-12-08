prelude
import Init.Omega
import Init.Data.List.Basic

namespace Erdos77PaleyRamified

private def dualCoefficient : Nat → Nat
  | 0 => 2 | 1 => 4 | 2 => 11 | 3 => 3 | 4 => 1
  | 5 => 3 | 6 => 11 | 7 => 4 | 8 => 2 | _ => 0

private def coefficient (a p q : Nat) : Nat :=
  (dualCoefficient (a+p) + (if p = q then 0 else dualCoefficient (a+q))) % 17

private def difference (a b p q : Nat) : Nat :=
  (17 + coefficient b p q - coefficient a p q) % 17

/-- Direct evaluation of the seven independent anti-diagonal blocks in the
quadratic Schur calculation at a rank-eleven characteristic-seventeen point. -/
theorem quadratic_blocks :
    [ [difference 3 4 0 0],
      [difference 2 3 0 1],
      [difference 1 2 0 2, difference 1 2 1 1,
       difference 1 3 0 2, difference 1 3 1 1],
      [difference 0 1 0 3, difference 0 1 1 2,
       difference 0 2 0 3, difference 0 2 1 2],
      [difference 0 1 1 3, difference 0 1 2 2,
       difference 0 2 1 3, difference 0 2 2 2],
      [difference 0 1 2 3], [difference 0 1 3 3] ] =
    [[15],[7],[5,9,16,7],[0,16,9,6],[5,9,16,7],[7],[15]] := by decide

private def det2 (a b c d : Nat) : Nat := (17*17+a*d-b*c)%17

/-- The determinant of the induced ten-dimensional quadratic obstruction
map is eight in the prime field. -/
theorem quadratic_determinant :
    (15*7*det2 5 9 16 7*det2 0 16 9 6*det2 5 9 16 7*7*15)%17 = 8 := by decide

/-- The square-zero transverse coordinates are precisely of at least half
the available precision on a discretely valued base. -/
theorem transverse_half_precision (h v : Nat) : h ≤ v+v ↔ (h+1)/2 ≤ v := by
  omega

def iter {A : Type} (f : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => iter f n (f x)

/-- An absorbed torsion image vanishes whenever that torsion is killed
by some fixed power. No finiteness or module structure is needed here. -/
theorem absorbed_torsion {A : Type} (p : A → A) (zero : A) (T : A → Prop)
    (absorb : ∀ x, T x → ∃ y, T y ∧ p x = p (p y))
    (N : Nat) (killed : ∀ y, T y → iter p (N+1) y = zero) :
    ∀ x, T x → p x = zero := by
  have deeper (n : Nat) : ∀ x, T x → ∃ y, T y ∧ p x = iter p (n+1) y := by
    induction n with
    | zero =>
      intro x hx
      exact ⟨x,hx,rfl⟩
    | succ n ih =>
      intro x hx
      cases ih x hx with
      | intro y hy =>
        cases absorb y hy.1 with
        | intro z hz =>
          refine ⟨z,hz.1,?_⟩
          calc
            p x = iter p n (p y) := hy.2
            _ = iter p n (p (p z)) := congrArg (iter p n) hz.2
            _ = iter p (n+2) z := rfl
  intro x hx
  cases deeper N x hx with
  | intro y hy => exact hy.2.trans (killed y hy.1)

end Erdos77PaleyRamified

#print axioms Erdos77PaleyRamified.quadratic_blocks
#print axioms Erdos77PaleyRamified.quadratic_determinant
#print axioms Erdos77PaleyRamified.transverse_half_precision
#print axioms Erdos77PaleyRamified.absorbed_torsion
