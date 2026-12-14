import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1

/-! Reduce the bounded two-exception graph statement to normalization and three longest-path ranges. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
open SimpleGraph

/-- A counterexample yields two nonadjacent degree-two exceptions, independent high-degree vertices, and a longest path. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 21 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    (¬ ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) →
    ∃ (X : Type) (_ : Fintype X) (K : SimpleGraph X) (_ : DecidableRel K.Adj) (a b : X) (xs : List X),
      Fintype.card X ≤ 21 ∧
      a ≠ b ∧
      K.degree a = 2 ∧
      K.degree b = 2 ∧
      (∀ v, 2 ≤ K.degree v) ∧
      (∀ v, K.degree v = 2 → v = a ∨ v = b) ∧
      (∀ u v, K.degree u = 2 → K.degree v = 2 → ¬ K.Adj u v) ∧
      (∀ u v, K.degree u = 2 → K.Adj u v → K.degree v ≤ 3) ∧
      (∀ u v, 4 ≤ K.degree u → 4 ≤ K.degree v → ¬ K.Adj u v) ∧
      3 ≤ xs.length ∧ xs.Nodup ∧ xs.IsChain K.Adj ∧
      (∀ ys : List X, ys.Nodup → ys.IsChain K.Adj → ys.length ≤ xs.length) ∧
      ¬ ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K

/-- Short longest paths give exact finite endpoint calculations without any restriction on the number of unnamed vertices beyond the ambient order bound. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X] (K : SimpleGraph X) [DecidableRel K.Adj] (a b : X),
    Fintype.card X ≤ 21 →
    a ≠ b →
    K.degree a = 2 →
    K.degree b = 2 →
    (∀ v, 2 ≤ K.degree v) →
    (∀ v, K.degree v = 2 → v = a ∨ v = b) →
    (∀ u v, K.degree u = 2 → K.degree v = 2 → ¬ K.Adj u v) →
    (∀ u v, K.degree u = 2 → K.Adj u v → K.degree v ≤ 3) →
    (∀ u v, 4 ≤ K.degree u → 4 ≤ K.degree v → ¬ K.Adj u v) →
    ∀ xs : List X, xs.Nodup → xs.IsChain K.Adj →
    (∀ ys : List X, ys.Nodup → ys.IsChain K.Adj → ys.length ≤ xs.length) →
    3 ≤ xs.length → xs.length ≤ 12 → ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K

/-- A longest path on 21 vertices spans the graph, so every potential neighbor has a name. -/
def H3 : Prop :=
  ∀ (X : Type) [Fintype X] (K : SimpleGraph X) [DecidableRel K.Adj] (a b : X),
    Fintype.card X ≤ 21 →
    a ≠ b →
    K.degree a = 2 →
    K.degree b = 2 →
    (∀ v, 2 ≤ K.degree v) →
    (∀ v, K.degree v = 2 → v = a ∨ v = b) →
    (∀ u v, K.degree u = 2 → K.degree v = 2 → ¬ K.Adj u v) →
    (∀ u v, K.degree u = 2 → K.Adj u v → K.degree v ≤ 3) →
    (∀ u v, 4 ≤ K.degree u → 4 ≤ K.degree v → ¬ K.Adj u v) →
    ∀ xs : List X, xs.Nodup → xs.IsChain K.Adj →
    (∀ ys : List X, ys.Nodup → ys.IsChain K.Adj → ys.length ≤ xs.length) →
    xs.length = 21 → ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K

/-- At intermediate longest-path lengths, endpoint rotations restrict the new neighbors that may lie outside the path. -/
def H4 : Prop :=
  ∀ (X : Type) [Fintype X] (K : SimpleGraph X) [DecidableRel K.Adj] (a b : X),
    Fintype.card X ≤ 21 →
    a ≠ b →
    K.degree a = 2 →
    K.degree b = 2 →
    (∀ v, 2 ≤ K.degree v) →
    (∀ v, K.degree v = 2 → v = a ∨ v = b) →
    (∀ u v, K.degree u = 2 → K.degree v = 2 → ¬ K.Adj u v) →
    (∀ u v, K.degree u = 2 → K.Adj u v → K.degree v ≤ 3) →
    (∀ u v, 4 ≤ K.degree u → 4 ≤ K.degree v → ¬ K.Adj u v) →
    ∀ xs : List X, xs.Nodup → xs.IsChain K.Adj →
    (∀ ys : List X, ys.Nodup → ys.IsChain K.Adj → ys.length ≤ xs.length) →
    13 ≤ xs.length → xs.length ≤ 20 → ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro normalize short spanning intermediate V _ G _ M many cap few floor ordinary
  classical
  by_contra absent
  obtain ⟨X,fx,K,dk,a,b,xs,bound,apart,atA,atB,minK,onlyTwo,separated,near,independent,lo,simple,chain,maximal,free⟩ :=
    normalize V G M many cap few floor ordinary absent
  let : Fintype X := fx
  let : DecidableRel K.Adj := dk
  apply free
  by_cases small : xs.length ≤ 12
  · exact short X K a b bound apart atA atB minK onlyTwo separated near independent xs simple chain maximal lo small
  · have upper := simple.length_le_card.trans bound
    by_cases all : xs.length = 21
    · exact spanning X K a b bound apart atA atB minK onlyTwo separated near independent xs simple chain maximal all
    · exact intermediate X K a b bound apart atA atB minK onlyTwo separated near independent xs simple chain maximal (by omega) (by omega)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
