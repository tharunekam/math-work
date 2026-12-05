import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

/-- The positive graph with exterior-neighbor matching 1 along a distance-5 path. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,8), (5,9), (1,10)] : List (ℕ × ℕ)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The positive graph with exterior-neighbor matching 2 along a distance-5 path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,7), (4,8), (5,9), (1,10)] : List (ℕ × ℕ)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The positive graph with exterior-neighbor matching 4 along a distance-5 path. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,8), (4,8), (5,9), (1,10)] : List (ℕ × ℕ)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro case1 case2 case4 V _ G _ a b conn distance cap floor ordinary atA atB near seed
  rcases seed with placement1 | placement2 | placement4
  · exact case1 V G a b conn distance cap floor ordinary atA atB near placement1
  · exact case2 V G a b conn distance cap floor ordinary atA atB near placement2
  · exact case4 V G a b conn distance cap floor ordinary atA atB near placement4

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
