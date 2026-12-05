import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open SimpleGraph

/-- The positive graph with exterior-neighbor matching 5 along a distance-5 path. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,7), (5,8), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The positive graph with exterior-neighbor matching 9 along a distance-5 path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,8), (5,8), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The positive graph with exterior-neighbor matching 10 along a distance-5 path. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,7), (4,8), (5,8), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The positive graph with exterior-neighbor matching 17 along a distance-5 path. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,8), (5,9), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro case5 case9 case10 case17 V _ G _ a b conn distance cap floor ordinary atA atB near seed
  rcases seed with placement5 | placement9 | placement10 | placement17
  · exact case5 V G a b conn distance cap floor ordinary atA atB near placement5
  · exact case9 V G a b conn distance cap floor ordinary atA atB near placement9
  · exact case10 V G a b conn distance cap floor ordinary atA atB near placement10
  · exact case17 V G a b conn distance cap floor ordinary atA atB near placement17

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
