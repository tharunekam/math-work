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


/-
Dominant-source four-coordinate classification in the two canonical lower
root orientations. The source dominates all three lower root directions.

The source-local tournament tags are h=(j→k), x=(j→l), y=(k→l).
Terminal bits u,v,w,t respectively omit source,j,k,l. In the transitive
lower root orientation, z is the remaining lower singleton tag. In the
cyclic lower root orientation no such tag is needed.

These are exact finite truth-table lemmas. Relabelling arbitrary graph
vertices, defect charging, and asymptotic counting are separate tasks.
-/

namespace MathFleet.W33.DominantSource

open MathFleet.W33.MixedFourCube

theorem transitive_dominant_iff (h x y z u v w t : Bool) :
    transitiveCheck h x y z u v w t = true ↔
      x = (!h) ∧ y = h ∧ u = false ∧ v = true ∧ w = true ∧ t = true := by
  constructor
  · exact transitive_exact_table h x y z u v w t
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases h <;> cases z <;> decide +kernel

def cyclicLowerCheck (h x y u v w t : Bool) : Bool :=
  exactStep h x t w &&
  exactStep (!h) y t v &&
  exactStep (!x) (!y) w v &&
  exactStep true true t u &&
  exactStep true true w u &&
  exactStep true true v u

theorem cyclic_lower_dominant_iff (h x y u v w t : Bool) :
    cyclicLowerCheck h x y u v w t = true ↔
      x = (!h) ∧ y = h ∧ u = false ∧ v = true ∧ w = true ∧ t = true := by
  cases h <;> cases x <;> cases y <;> cases u <;> cases v <;>
    cases w <;> cases t <;> decide +kernel

def sourceCyclic (h x y : Bool) : Prop :=
  bit h + bit x = 1 ∧ bit (!h) + bit y = 1 ∧ bit (!x) + bit (!y) = 1

theorem sourceCyclic_iff (h x y : Bool) :
    sourceCyclic h x y ↔ x = (!h) ∧ y = h := by
  cases h <;> cases x <;> cases y <;> decide +kernel

def dominantCheck (lowerCyclic h x y z u v w t : Bool) : Bool :=
  if lowerCyclic then cyclicLowerCheck h x y u v w t
  else transitiveCheck h x y z u v w t

theorem dominant_iff (lowerCyclic h x y z u v w t : Bool) :
    dominantCheck lowerCyclic h x y z u v w t = true ↔
      x = (!h) ∧ y = h ∧ u = false ∧ v = true ∧ w = true ∧ t = true := by
  cases lowerCyclic
  · exact transitive_dominant_iff h x y z u v w t
  · exact cyclic_lower_dominant_iff h x y u v w t

theorem dominant_source_classification (lowerCyclic h x y z u v w t : Bool) :
    dominantCheck lowerCyclic h x y z u v w t = true ↔
      sourceCyclic h x y ∧ u = false ∧ v = true ∧ w = true ∧ t = true := by
  simp only [dominant_iff, sourceCyclic_iff, and_assoc]

end MathFleet.W33.DominantSource
#print "FLEET_AUDIT_5b6d48e3f7ffb73f58985caad7afd276"
#print axioms _root_.MathFleet.W33.MixedFourCube.transitive_exact_table
#print "FLEET_AUDIT_4994da47c297e52dd5aaea6214de9b6f"
#print axioms _root_.MathFleet.W33.MixedFourCube.cyclic_exact_table
#print "FLEET_AUDIT_69d8affb95a889ae754c6f5f97e63133"
#print axioms _root_.MathFleet.W33.DominantSource.transitive_dominant_iff
#print "FLEET_AUDIT_004506616c65b5afa0d07d0603d633ec"
#print axioms _root_.MathFleet.W33.DominantSource.cyclic_lower_dominant_iff
#print "FLEET_AUDIT_597a72bfdabd0a07b6a6beb93bf37458"
#print axioms _root_.MathFleet.W33.DominantSource.sourceCyclic_iff
#print "FLEET_AUDIT_afb39bba9ca355263e613109ea666be1"
#print axioms _root_.MathFleet.W33.DominantSource.dominant_iff
#print "FLEET_AUDIT_74d111c0f405bbd510046e6d9c5bccd0"
#print axioms _root_.MathFleet.W33.DominantSource.dominant_source_classification
