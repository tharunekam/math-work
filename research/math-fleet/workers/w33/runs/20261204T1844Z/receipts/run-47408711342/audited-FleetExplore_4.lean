import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Finite local truth-table certificates for mixed four-coordinate cubes.
The root has three open directions i,j,k and one closed direction c.
The first three layers are assumed to have no eligible two-step loss.
`exactStep` checks both square-freeness and zero loss for one bottom pair.
These finite statements need a separate graph-theoretic bridge before they
can be used as a theorem about arbitrary cube graphs.
-/

namespace MathFleet.W33.MixedFourCube

def bit (b : Bool) : Nat := if b then 1 else 0

def exactStep (a b u v : Bool) : Bool :=
  if a || b then decide (bit a * bit u + bit b * bit v = 1) else true

/-- Root tournament i->j, i->k, j->k. Tags h,x,y,z correspond to
ij->ijk, ij->ijc, ik->ikc, jk->jkc. Terminal bits u,v,w,t are indexed
by the omitted coordinate i,j,k,c respectively. -/
def transitiveCheck (h x y z u v w t : Bool) : Bool :=
  exactStep h x t w &&
  exactStep (!h) y t v &&
  exactStep true z t u &&
  exactStep (!x) (!y) w v &&
  exactStep true (!z) w u &&
  exactStep true true v u

theorem transitive_exact_table :
    ∀ h x y z u v w t : Bool,
      transitiveCheck h x y z u v w t = true →
        x = (!h) ∧ y = h ∧ u = false ∧ v = true ∧ w = true ∧ t = true := by
  decide +kernel

/-- Root cycle i->j->k->i. Tags x,y,z are respectively
ij->ijc, jk->jkc, ki->ikc. Terminal bits use the same convention. -/
def cyclicCheck (x y z u v w t : Bool) : Bool :=
  exactStep true x t w &&
  exactStep true y t u &&
  exactStep true z t v &&
  exactStep (!x) true w v &&
  exactStep (!y) true u w &&
  exactStep (!z) true v u

theorem cyclic_exact_table :
    ∀ x y z u v w t : Bool,
      cyclicCheck x y z u v w t = true →
        x = true ∧ y = true ∧ z = true ∧
        u = true ∧ v = true ∧ w = true ∧ t = false := by
  intro x y z u v w t
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;>
    cases w <;> cases t <;> decide +kernel

end MathFleet.W33.MixedFourCube
#print "FLEET_AUDIT_be2485b97a7d7dacd77ae054cbdbbeb9"
#print axioms _root_.MathFleet.W33.MixedFourCube.transitive_exact_table
#print "FLEET_AUDIT_9db9ee99798a9e8bcb04b786e7cc3cd9"
#print axioms _root_.MathFleet.W33.MixedFourCube.cyclic_exact_table
