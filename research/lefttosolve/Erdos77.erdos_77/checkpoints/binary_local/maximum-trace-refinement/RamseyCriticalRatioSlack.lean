import RamseyGraphRatioSlack
import RamseyCriticalQuantiles
import RamseyTraceRatio

namespace Erdos77Overlap

open SimpleGraph

/-- Every actual high-jump critical graph at the quarter-tail threshold
yields a positive finite improvement to the factor 1156/33 numerator. -/
theorem actual_critical_ratio_slack (k : ℕ) (large : 870≤k)
    (high : 8*(diagonalRamsey k-1)<diagonalRamsey (k+1)-2) :
    let n := diagonalRamsey (k+1)-1
    let D := diagonalRamsey k-1
    3*((n-D)+1)+4*D*(33*(n-1))<4*D*(1156*D) := by
  classical
  let n := diagonalRamsey (k+1)-1
  let D := diagonalRamsey k-1
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_critical_graph (show 0<k+1 by omega)
  have choose := critical_low_rows_quarter k large G red blue high
  have applySide (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
      (r : H.CliqueFree (k+1)) (b : Hᶜ.CliqueFree (k+1))
      (few : 4*(lowRows H D (n-D)).card<n) :
      3*((n-D)+1)+4*D*(33*(n-1))<4*D*(1156*D) := by
    have caps (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (rJ : J.CliqueFree (k+1))
        (bJ : Jᶜ.CliqueFree (k+1)) (u : Fin n) : J.degree u≤34*D := by
      simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
        Erdos77Traces.degree_cap J (by omega : 256≤k) u rJ bJ
    have ct : 4*(Finset.univ.filter (fun u => rowShortfall H D u≤n-D)).card<Fintype.card (Fin n) := by
      simpa only [Fintype.card_fin,lowRows] using few
    have answer := graph_ratio_tail H D 34 4 (n-D) (by decide) (by decide)
      (opposite_ramsey_cap H k r b) (caps H r b) (caps Hᶜ b (by simpa using r)) ct
    simpa only [Fintype.card_fin] using answer
  rcases choose with r | b
  · exact applySide G red blue r
  · exact applySide Gᶜ blue (by simpa using red) b

end Erdos77Overlap

#print axioms Erdos77Overlap.actual_critical_ratio_slack
