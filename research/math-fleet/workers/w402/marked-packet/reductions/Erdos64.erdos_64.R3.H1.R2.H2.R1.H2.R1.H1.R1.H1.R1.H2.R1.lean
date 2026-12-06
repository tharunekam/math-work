import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph

/-- The marked diagram 14727 occurs after excluding earlier diagrams. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 3 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,1),(3,2),(4,0),(5,1),(6,4),(7,2),(8,4),(9,5),(10,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- Every listed marked diagram is absent. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 3 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (¬ (∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,1),(3,2),(4,0),(5,1),(6,4),(7,2),(8,4),(9,5),(10,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 V _ G _ a b conn dist cap floor ordinary atA atB near
  by_cases p0 : (∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,1),(3,2),(4,0),(5,1),(6,4),(7,2),(8,4),(9,5),(10,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))
  · exact h1 V G a b conn dist cap floor ordinary atA atB near p0
  exact h2 V G a b conn dist cap floor ordinary atA atB near p0

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
