import OrdinaryEdge
namespace PentominoPhysical
open OMA.S_oeis_a214294
open PentominoRowScan (successors)
open PentominoOrdinaryFrontier (farCandidates)

/-- Extract two compatible prefix walks from the same official packing. A
caller supplies the hole masks along the two prefixes and verifies the two
mandatory seam rows against the real board. -/
theorem paired_physical_walks {n d k f : Nat} (width : n=k+f+2) (deep : d≤n)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) (left right : Nat→Nat)
    (near : ∀ x<k, rowMask d x (defect (n:=n) F)=left x)
    (far : ∀ x<f, rowMask d x (fun z=>defect (n:=n) F (flipPoint n z))=right x)
    (clear : ∀ x, x=k ∨ x=k+1 → ∀ y<d, ¬defect (n:=n) F (x,y)) :
    ∃ nearPath farPath : Nat→Nat, nearPath 0=0 ∧ farPath 0=0 ∧
      (∀ u<k, nearPath (u+1)∈successors d (nearPath u) (left u)) ∧
      (∀ u<f, farPath (u+1)∈successors d (farPath u) (right u)) ∧
      farPath f∈farCandidates d (nearPath k) := by
  obtain ⟨active,cover,unique⟩ := physical_assignment pack
  refine ⟨physicalFront active d,physicalFront (reflectedActive active) d,
    front_zero active,front_zero _,?_,?_,?_⟩
  · intro u hu
    rw [←near u hu]
    apply physical_successor _ unique
    intro y hy
    rw [defect_iff cover (by dsimp; omega) (by dsimp; omega),visible_cell hy]
  · intro u hu
    rw [←far u hu]
    apply physical_successor _ (reflected_unique unique)
    intro y hy
    have a : (flipPoint n (u,y)).1<n := by dsimp [flipPoint]; omega
    have b : (flipPoint n (u,y)).2<n := by dsimp [flipPoint]; omega
    rw [defect_iff cover a b,←reflected_cell (active:=active) (p:=(u,y)) (by dsimp; omega)
      (by dsimp; omega),visible_cell hy]
  · apply physical_far active width unique
    intro x which y yd
    by_contra neg
    have boardX : x<n := by rcases which with h|h <;> omega
    exact clear x which y yd ((defect_iff cover (p:=(x,y)) boardX (by dsimp; omega)).mpr neg)

end PentominoPhysical
#print axioms PentominoPhysical.paired_physical_walks
