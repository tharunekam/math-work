import NineClosedSevenAll
import NineListedPhysicalRoots
import NineSharpRealizedChart

namespace Erdos132.NineTwoMatchings
open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.NineExteriorGeometry
open Erdos132.NinePhysicalWeights Erdos132.NineSharpReduction
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

private theorem excludes_seven {A : Finset Plane} {p : Fin 9 ≃ A} {d : Colouring 9 5}
    (actual : Realizable d) (a b : Fin 5) (which : (a=3 ∧ b=4) ∨ (a=4 ∧ b=3))
    (ordinary : ∀i : Fin 5,i.val<3 → 10≤pairCount d i)
    (rare : pairCount d 3+pairCount d 4≤6) (blue : 0<pairCount d 3) (red : 0<pairCount d 4)
    (frame : SevenFrame A p d a b) : False := by
  obtain ⟨_,_,_,j,lo,hi,f,m,mark,few,isolated⟩ := frame
  obtain ⟨r,hr,e,c3,c4,_⟩ := NineRootNormalization.seven f m mark lo hi few isolated
  have special : (e.colour 3=3 ∧ e.colour 4=4) ∨ (e.colour 3=4 ∧ e.colour 4=3) := by
    rcases which with h|h
    · exact Or.inr ⟨c3.trans h.2,c4.trans h.1⟩
    · exact Or.inl ⟨c3.trans h.2,c4.trans h.1⟩
  apply NineClosedSeven.marked r hr actual e
  · exact fun z h => ordinary _ (ordinary_hues e.colour special z h)
  · rcases special with h|h <;> rw [h.1,h.2] <;> omega
  · rcases special with h|h <;> rw [h.1] <;> assumption
  · rcases special with h|h <;> rw [h.2] <;> assumption

/-- Every physical nine-site counterexample to three rare distances has
exactly two exceptional triple matchings and one of the 34 retained
marked six-site anchors. -/
theorem necessary (A : Finset Plane) (size : A.card=9) (bad : (rareDistances A).card<3) :
    ∃ (p : Fin 9 ≃ A) (L : Fin 5→ℝ) (d : Colouring 9 5),
      Function.Injective L ∧ (∀i,L i∈NineTenReduction.spectrum A) ∧ Realizable d ∧
      (∀i k,i≠k → dist (p i).val (p k).val=L (label d i k)) ∧
      (∀i,pairMultiplicity A (L i)=pairCount d i) ∧
      (∀i : Fin 5,i.val<3→10≤pairCount d i) ∧ SixFrame A p L d 4 3 := by
  obtain ⟨p,L,d,inj,palette,real,distances,counts,big,budget,choice⟩ :=
    actual_marked_chart A size bad
  have nums (i : Fin 5) : pairMultiplicity A (L i)=pairCount d i := counts i
  have ordinary (i : Fin 5) (h : i.val<3) : 10≤pairCount d i := nums i ▸ big i h
  have rare : pairCount d 3+pairCount d 4≤6 := by simpa only [nums] using budget
  have positive (i : Fin 5) : 0<pairCount d i := nums i ▸ CollinearRare.realized_pos (palette i)
  refine ⟨p,L,d,inj,palette,real,distances,nums,ordinary,?_⟩
  rcases choice with first|second|both
  · exact (excludes_seven real 4 3 (Or.inr ⟨rfl,rfl⟩) ordinary rare (positive 3) (positive 4) first).elim
  · exact (excludes_seven real 3 4 (Or.inl ⟨rfl,rfl⟩) ordinary rare (positive 3) (positive 4) second).elim
  · exact both

end Erdos132.NineTwoMatchings
#print axioms Erdos132.NineTwoMatchings.necessary
