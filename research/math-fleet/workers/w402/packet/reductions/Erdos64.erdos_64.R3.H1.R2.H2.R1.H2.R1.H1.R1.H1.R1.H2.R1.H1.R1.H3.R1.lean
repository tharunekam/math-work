import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

open SimpleGraph

/-- The positive graph with exterior-neighbor matching 5 along a distance-4 path. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 4 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 8 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,1), (0,5), (2,5), (3,6), (4,6), (1,7)] : List (ℕ × ℕ)),
        e.1 < 8 ∧ e.2 < 8 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The positive graph with exterior-neighbor matching 9 along a distance-4 path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 4 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 8 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,1), (0,5), (2,5), (3,6), (4,7), (1,7)] : List (ℕ × ℕ)),
        e.1 < 8 ∧ e.2 < 8 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro case5 case9 V _ G _ a b conn distance cap floor ordinary atA atB near seed
  rcases seed with placement5 | placement9
  · exact case5 V G a b conn distance cap floor ordinary atA atB near placement5
  · exact case9 V G a b conn distance cap floor ordinary atA atB near placement9

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
