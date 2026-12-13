import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1
open SimpleGraph

/-- Shortest intermediate longest paths; retain every original graph hypothesis. -/
def H1 : Prop :=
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
    13 ≤ xs.length → xs.length ≤ 15 → ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K

/-- The length-sixteen case; retain every original graph hypothesis. -/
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
    xs.length = 16 → ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K

/-- Intermediate lengths seventeen and eighteen; retain every original graph hypothesis. -/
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
    17 ≤ xs.length → xs.length ≤ 18 → ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K

/-- Intermediate lengths nineteen and twenty; retain every original graph hypothesis. -/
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
    19 ≤ xs.length → xs.length ≤ 20 → ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2.H4 := by
  intro short sixteen middle upper X _ K _ a b bound apart atA atB floor exceptional separated near independent xs simple chain maximal lo hi
  by_cases small : xs.length ≤ 15
  · exact short X K a b bound apart atA atB floor exceptional separated near independent xs simple chain maximal lo small
  · by_cases eq16 : xs.length = 16
    · exact sixteen X K a b bound apart atA atB floor exceptional separated near independent xs simple chain maximal eq16
    · by_cases mid : xs.length ≤ 18
      · exact middle X K a b bound apart atA atB floor exceptional separated near independent xs simple chain maximal (by omega) mid
      · exact upper X K a b bound apart atA atB floor exceptional separated near independent xs simple chain maximal (by omega) hi

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1
