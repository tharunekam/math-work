import OriginalQuarticGridTree
import ActualOriginalSignalSignedSubscores

namespace E138Regularity.Higher
open Finset Complex Classical E138Regularity.Straightening OMA.AP4Counting
open scoped BigOperators

/-- Split the actual quadratic correlation on all disjoint full blocks
of a selected terminal grid. Each of the four signed branches sums the
original component on its own canonical physical points. -/
noncomputable def OriginalQuarticGridTree.signedLeafScore {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (i : ↥D.J)
    (j : ↥(D.next i).J) : ℝ := by
  classical
  letI : Fact D.child.Prime := ⟨D.prime⟩
  let A := D.next i
  let G := A.leaf j
  let K₁ := 4*(2*D.L)
  let K₂ := 3*(2*A.L)
  let t₁ := D.a+D.q*((i.val.val*K₁:ℕ):ZMod p)
  let t₂ := A.a+A.q*((j.val.val*K₂:ℕ):ZMod D.child)
  let a₁ := originalPhysicalWindowStart t₁ D.b D.v
  let a₂ := originalPhysicalWindowStart t₂ A.b A.v
  let levels := [originalPositivePhysicalLevel K₂ a₂ A.q A.drift,originalPositivePhysicalLevel K₁ a₁ D.q D.drift]
  let g₁ (u : ZMod D.child) := D.component i (windowExtension K₁
    (originalWindowSignal D.P f ZMod.stdAddChar D.q t₁ D.b D.v) u)
  let g₂ (u : ZMod A.child) := G.component (windowExtension K₂
    (originalWindowSignal A.P g₁ ZMod.stdAddChar A.q t₂ A.b A.v) u)
  exact ∑ k : Fin (A.child/G.N),
    let start := G.a+G.r*((k.val*G.N:ℕ):ZMod A.child)
    ∑ ns ∈ physicalLiftCandidates 2, ‖∑ v ∈ range G.N,
      let z := start+v • G.r
      if NormalizedPhysicalWord levels (z.val:ℤ) 0 ((p:ℤ)-1) ns then
        (g₂ z:ℂ)*quadraticPhase (G.θ start) (G.φ start) v else 0‖

theorem OriginalQuarticGridTree.score_le_signed_leaf {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (i : ↥D.J)
    (j : ↥(D.next i).J) : ((D.next i).leaf j).score≤D.signedLeafScore i j := by
  classical
  letI : Fact D.child.Prime := ⟨D.prime⟩
  let A := D.next i
  let G := A.leaf j
  let K₁ := 4*(2*D.L)
  let K₂ := 3*(2*A.L)
  let t₁ := D.a+D.q*((i.val.val*K₁:ℕ):ZMod p)
  let t₂ := A.a+A.q*((j.val.val*K₂:ℕ):ZMod D.child)
  unfold OriginalTerminalGrid.score actualTerminalGridScore OriginalQuarticGridTree.signedLeafScore
  apply Finset.sum_le_sum
  intro k _
  let start := G.a+G.r*((k.val*G.N:ℕ):ZMod A.child)
  exact signed_subscores_of_original_two_stage_window K₁ K₂ G.N D.P A.P f
    ZMod.stdAddChar ZMod.stdAddChar D.q t₁ D.b D.v A.q t₂ A.b A.v D.drift A.drift
    (D.component i) G.component (D.re_or_im i) G.re_or_im
    (fun v : ℕ => start+v • G.r) (fun v => quadraticPhase (G.θ start) (G.φ start) v)

/-- The complete genuine nested inverse tree retains its full quantitative
ambient mass after splitting every one of its actual terminal correlations
into the two positive-parent lift digits. -/
theorem OriginalQuarticGridTree.total_signed_original_mass {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (bp : 0<β') :
    (β*β'*terminalCorrelationGain β'/(2:ℝ)^22)*(p:ℝ)≤∑ i : ↥D.J, ∑ j : ↥(D.next i).J, D.signedLeafScore i j := by
  classical
  exact (D.total bp).1.trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => D.score_le_signed_leaf i j)))

end E138Regularity.Higher
