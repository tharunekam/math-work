import FourPointScaleGap
import TerminalStarBudget

namespace Erdos132.FourPointTerminal
open Finset Erdos132.CircleIncidence Erdos132.TerminalCircleCover
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- Any four distinct Euclidean sites determine at least two distinct
realized distances whose doubles are absent from the entire configuration. -/
theorem two_terminals (A : Finset Plane) (size : 3<A.card) :
    2≤(TerminalAnnulus.terminals (spectrum A)).card := by
  classical
  obtain ⟨s,hs,t,ht,order,ratio⟩ := FourPointScaleGap.close_lengths A size
  have positive {d : ℝ} (hd : d ∈ FourPointSeparated.lengths A) : 0<d := by
    obtain ⟨⟨x,y⟩,edge,rfl⟩ := mem_image.mp hd
    exact dist_pos.mpr (mem_offDiag.mp edge).2.2
  let J := TerminalAnnulus.halfOpen (spectrum A) (t/2)
  have first : s ∈ J := mem_filter.mpr ⟨hs,by linarith,by linarith⟩
  have target := positive ht
  have second : t ∈ J := mem_filter.mpr ⟨ht,by linarith,by linarith⟩
  have count : 1<J.card := one_lt_card.mpr ⟨s,first,t,second,order.ne⟩
  exact count.trans_le (TerminalAnnulus.half_open_card _ _ (by linarith))

/-- A hypothetical configuration with only one rare length has a frequent
terminal length, realized at a three-direction star about an original site. -/
theorem frequent_star (A : Finset Plane) (size : 3<A.card) (few : (rareDistances A).card≤1) :
    ∃ d ∈ TerminalAnnulus.terminals (spectrum A),
      A.card<pairMultiplicity A d ∧ TerminalStarBudget.Star A d := by
  classical
  have two := two_terminals A size
  have bigger : (rareDistances A).card<(TerminalAnnulus.terminals (spectrum A)).card := by omega
  obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card bigger
  obtain ⟨realized,absent⟩ := mem_filter.mp hd
  have large : A.card<pairMultiplicity A d := lt_of_not_ge (fun small =>
    out (mem_filter.mpr ⟨realized,CollinearRare.realized_pos realized,small⟩))
  exact ⟨d,hd,large,TerminalStarBudget.terminal_frequent large absent⟩

end Erdos132.FourPointTerminal

#print axioms Erdos132.FourPointTerminal.two_terminals
#print axioms Erdos132.FourPointTerminal.frequent_star
