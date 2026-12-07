module
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finite.Defs

@[expose] public section
set_option maxRecDepth 4096

namespace W868.FiveWordRamsey

structure Gaps (M : Type*) where
  g0 : M
  g1 : M
  g2 : M
  g3 : M
  g4 : M
  g5 : M
  g6 : M
  g7 : M

abbrev Colouring (M K : Type*) := M → M → M → M → M → M → K

def leftEdge {M K : Type*} [Semigroup M] (C : Colouring M K) (a b : M) (g : Gaps M) : K :=
  C g.g0 g.g1 g.g2 g.g3 g.g4 (g.g5*a*g.g6*b*g.g7)

def rightEdge {M K : Type*} [Semigroup M] (C : Colouring M K) (a b : M) (g : Gaps M) : K :=
  C (g.g0*a*g.g1*b*g.g2) g.g3 g.g4 g.g5 g.g6 g.g7

def longEdge {M K : Type*} [Semigroup M] (C : Colouring M K) (a b : M) (g : Gaps M) : K :=
  C g.g0 g.g1 (g.g2*a*g.g3) (g.g4*b*g.g5) g.g6 g.g7

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.leftEdge
