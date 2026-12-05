import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R3

/-! Suppress a degree-two root in a bridgeless near-cubic graph and lift paths from the resulting marked edge. -/

namespace W405
open SimpleGraph
open scoped Classical

def Dyadic {U : Type} (F : SimpleGraph U) : Prop :=
  ∃ (k : ℕ) (v : U) (c : F.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def Lift {V U : Type} (G : SimpleGraph V) (r : V) (F : SimpleGraph U) (x y : U) : Prop :=
  (∀ p : F.Walk x y, p.IsPath → ∃ c : G.Walk r r, c.IsCycle ∧ c.length = p.length + 2) ∨
  (∀ p : F.Walk x y, p.IsPath → ∀ j : ℕ, (j = 3 ∨ j = 4) →
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = p.length + j)

def Marked {V : Type} [Fintype V] (G : SimpleGraph V) (r : V) : Prop :=
  ∃ (n : ℕ) (_ : n < Fintype.card V) (H : SimpleGraph (Fin n))
    (_ : DecidableRel H.Adj) (u v : Fin n) (_ : H.Adj u v),
    H.Connected ∧ (∀ w, H.degree w = 3) ∧
    (∀ ⦃x y⦄, H.Adj x y → ¬ H.IsBridge s(x,y)) ∧
    let J := H.deleteEdges {s(u,v)}
    ¬ Dyadic J ∧ Lift G r J u v

end W405
