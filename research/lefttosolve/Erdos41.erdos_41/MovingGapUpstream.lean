module
prelude
public import StructuralUpstream
public import UniformMovingRankTail

@[expose] public section
namespace Erdos41.MovingGapUpstream
open CubicGapCharge CubicGapPartition WideDyadicHarmonic

noncomputable def ranks (f : ℕ → ℕ) (m N K : ℕ) : Finset ℕ :=
  (Finset.Ico m N).filter (fun j => K*(j+1)^2<f (j+1)-f j)

private theorem selected_finset (f : ℕ → ℕ) (m N K : ℕ) : (selected m N K f).toFinset=ranks f m N K := by
  ext j
  rw [List.mem_toFinset,selected_mem,ranks,Finset.mem_filter,Finset.mem_Ico]
  exact ⟨fun ⟨lo,hi,h⟩ => ⟨⟨lo,hi⟩,h⟩,fun ⟨⟨lo,hi⟩,h⟩ => ⟨lo,hi,h⟩⟩

private theorem sum (xs : List ℕ) (nd : xs.Nodup) (w : ℕ → ℕ) : measure xs w=xs.toFinset.sum w := by
  induction xs with
  | nil => simp [WideDyadicHarmonic.measure]
  | cons j js ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp nd
    have nmem : j∉js.toFinset := fun h => absent (List.mem_toFinset.mp h)
    rw [List.toFinset_cons,Finset.sum_insert nmem]
    change w j+measure js w=w j+js.toFinset.sum w
    rw [ih nodup]

/-- For the original NtupleCondition, a threshold growing like the
cube root of the logarithmic width still carries positive gap mass.
The displayed endpoint cutoff is an explicit polynomial. -/
theorem tail (f : ℕ → ℕ) (inc : StrictMono f) (hA : NtupleCondition (Set.range f) 3)
    (K q m N : ℕ) (width : 12192768*(216*K+1)^3+640≤q) (mp : 0<m) (end_ : m*2^q≤N) :
    ∃T : ℕ,0<T ∧ q*T≤6612480*(ranks f m N K).sum (fun j => (486*T*(f (j+1)-f j))/(j+1)^3) := by
  let P := fun x : ℕ => ∃i,f i=x
  have valid : ListTripleBridge.Unique P := (list_B3_iff_upstream P).2 hA
  obtain ⟨T,tp,pay⟩ := UniformMovingRankTail.at_width K f (fun _ _ h => inc h) valid q
    (by rwa [UniformMovingRankTail.threshold_polynomial]) m N mp end_
  change q*T≤6612480*measure (selected m N K f) _ at pay
  rw [sum _ (CubicDeletionBox.pick_nodup _ List.nodup_range),selected_finset] at pay
  exact ⟨T,tp,pay⟩

/-- The corresponding finite lower bound for the normalized-gap square
uses the same polynomial width threshold and the same upstream hypothesis. -/
theorem square (f : ℕ → ℕ) (inc : StrictMono f) (hA : NtupleCondition (Set.range f) 3)
    (K q m N : ℕ) (width : 12192768*(216*K+1)^3+640≤q) (mp : 0<m) (end_ : m*2^q≤N) :
    ∃T : ℕ,0<T ∧ K*q*T≤6612480*(ranks f m N K).sum (fun j => (486*T*(f (j+1)-f j)^2)/(j+1)^5) := by
  let P := fun x : ℕ => ∃i,f i=x
  have valid : ListTripleBridge.Unique P := (list_B3_iff_upstream P).2 hA
  obtain ⟨T,tp,pay⟩ := UniformMovingRankTail.quadratic_at_width K f (fun _ _ h => inc h) valid q
    (by rwa [UniformMovingRankTail.threshold_polynomial]) m N mp end_
  rw [sum _ (CubicDeletionBox.pick_nodup _ List.nodup_range),selected_finset] at pay
  exact ⟨T,tp,pay⟩

end Erdos41.MovingGapUpstream
#print axioms Erdos41.MovingGapUpstream.tail
#print axioms Erdos41.MovingGapUpstream.square
