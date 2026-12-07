import Mathlib.Combinatorics.Hindman

namespace W868.FiveWordRamsey

universe u

open Filter
attribute [local instance] Ultrafilter.semigroup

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

private def good {M K : Type*} (C : Colouring M K) (k : K)
    (p0 p1 p2 p3 p4 p5 : Ultrafilter M) : Prop :=
  ∀ᶠ t0 in p0, ∀ᶠ t1 in p1, ∀ᶠ t2 in p2, ∀ᶠ t3 in p3, ∀ᶠ t4 in p4, ∀ᶠ t5 in p5,
    C t0 t1 t2 t3 t4 t5 = k

/-- Consecutive-gap pushforward, with the full ordered Fubini product. The
hypotheses are precisely the four products supplied by a minimal corner. -/
theorem finite_gap_of_products {M K : Type u} [Semigroup M] [Finite K]
    (a b : M) (C : Colouring M K) (e A B : Ultrafilter M)
    (hl : A * pure a * B * pure b * e = e)
    (hr : e * pure a * A * pure b * B = e)
    (hm : B * pure a * A = B) (hn : B * pure b * A = A) :
    ∃ g : Gaps M, leftEdge C a b g = rightEdge C a b g ∧
      rightEdge C a b g = longEdge C a b g := by
  let palette : Ultrafilter K := C <$> e <*> A <*> B <*> A <*> B <*> e
  obtain ⟨k,hk⟩ := Ultrafilter.eq_pure_of_finite palette
  have hgood : good C k e A B A B e := by
    change ∀ᶠ z in (palette : Filter K), z = k
    rw [hk]
    exact rfl
  let master : Ultrafilter (Gaps M) := Gaps.mk <$> e <*> A <*> B <*> A <*> B <*> A <*> B <*> e
  have hL : ∀ᶠ g in master, leftEdge C a b g = k := by
    change good C k e A B A B (A * pure a * B * pure b * e)
    simpa only [hl] using hgood
  have hR : ∀ᶠ g in master, rightEdge C a b g = k := by
    change good C k (e * pure a * A * pure b * B) A B A B e
    simpa only [hr] using hgood
  have hW : ∀ᶠ g in master, longEdge C a b g = k := by
    change good C k e A (B * pure a * A) (B * pure b * A) B e
    simpa only [hm,hn] using hgood
  obtain ⟨g,hg₁,hg₂,hg₃⟩ := (hL.and (hR.and hW)).exists
  exact ⟨g,hg₁.trans hg₂.symm,hg₂.trans hg₃.symm⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.finite_gap_of_products
