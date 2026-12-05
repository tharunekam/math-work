import LiteralFour
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Mathlib simple graphs without a literal quadrilateral are precisely the internal graphs. -/
namespace Ramsey552.SimpleFour
open EdgePentagons

def asSimple {V : Type} (g : Graph V) : SimpleGraph V where
  Adj := g.adj
  symm := ⟨fun _ _ e => g.symm e⟩
  loopless := ⟨g.loopless⟩

def ofSimple {V : Type} (G : SimpleGraph V) (free : ¬LiteralFour.HasFour G.Adj) : Graph V :=
  LiteralFour.pack G.Adj G.symm G.loopless free

@[simp] theorem ofSimple_adj {V : Type} (G : SimpleGraph V) (free : ¬LiteralFour.HasFour G.Adj)
    (a b : V) : (ofSimple G free).adj a b ↔ G.Adj a b := Iff.rfl

@[simp] theorem asSimple_ofSimple {V : Type} (G : SimpleGraph V) (free : ¬LiteralFour.HasFour G.Adj) :
    asSimple (ofSimple G free)=G := by cases G;rfl

@[simp] theorem ofSimple_asSimple {V : Type} (g : Graph V) :
    ofSimple (asSimple g) (LiteralFour.no_four g)=g := by cases g;rfl

def equivalence (V : Type) : Graph V ≃ {G : SimpleGraph V // ¬LiteralFour.HasFour G.Adj} where
  toFun g := ⟨asSimple g,LiteralFour.no_four g⟩
  invFun G := ofSimple G.val G.property
  left_inv := ofSimple_asSimple
  right_inv G := Subtype.ext (asSimple_ofSimple G.val G.property)

theorem representable {V : Type} (G : SimpleGraph V) :
    (¬LiteralFour.HasFour G.Adj) ↔ ∃ g : Graph V,asSimple g=G := by
  constructor
  · intro free;exact ⟨ofSimple G free,asSimple_ofSimple G free⟩
  · rintro ⟨g,rfl⟩;exact LiteralFour.no_four g

#print axioms equivalence
#print axioms representable
end Ramsey552.SimpleFour
