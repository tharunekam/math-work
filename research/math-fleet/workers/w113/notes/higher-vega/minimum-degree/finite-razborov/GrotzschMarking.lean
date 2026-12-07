import GrotzschPatterns
import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2

namespace W113.JinEndpoint

open SimpleGraph
open OMA.R_Erdos128_erdos_128_R2_H2_R2

def mark {V : Type} (v u : Fin 5 → V) (w : V) : Fin 11 → V :=
  ![v 0, v 1, v 2, v 3, v 4, u 0, u 1, u 2, u 3, u 4, w]

def observed {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v u : Fin 5 → V) (w x : V) (j : Fin 11) : Bool := decide (G.Adj x (mark v u w j))

def marked {V : Type} (G : SimpleGraph V) (v u : Fin 5 → V) (w : V) : Prop :=
  ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) ∧ G.Adj (u i) (v (i + 1)) ∧
    G.Adj (u i) (v (i + 4)) ∧ G.Adj w (u i)

theorem observed_valid {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (x : V) : valid (observed G v u w x) := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3; have h4 := hg 4
  simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
  exact ⟨(not_and_decide fun ha hb => not_adj_both hcf ha hb h0.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.2.2),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.2.2),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.2.2),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.2.2),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.2.2)⟩

end W113.JinEndpoint
