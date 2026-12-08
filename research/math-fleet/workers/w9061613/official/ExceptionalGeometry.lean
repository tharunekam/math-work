import ProjectedCornerEdges
import OddRectangle
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal

private theorem corner146 : triple 146=[(1,0),(2,5),(2,6)] := by decide +kernel
private theorem corner87 : triple 87=[(0,1),(5,2),(6,2)] := by decide +kernel

theorem impossible_exceptions {n a b c : Nat} (large : 30≤n) {F : Finset (Finset Cell)}
    (pack : IsPacking n F) (exception : a=146 ∨ a=87)
    (near : ∀ x<15, ∀ y<15, defect (n:=n) F (x,y) ↔ (x,y)∈triple a)
    (SW : matches (n:=n) F true false c) (NE : matches (n:=n) F false true b)
    (west : (zoneHoles n (BoardHoles n F) .west).card=0)
    (north : (zoneHoles n (BoardHoles n F) .north).card=0) : False := by
  have strips (x : Nat) (lo : 15≤x) (hi : x<22) (y : Nat) (hy : y<15) :
      ¬defect (n:=n) F (x,y) ∧ ¬defect (n:=n) F (y,x) := by
    by_cases centered : x<n-15
    · have location := clean_side_location large false false lo centered hy
      exact ⟨zone_zero west location.1,zone_zero north location.2⟩
    · let u:=n-1-x
      have bounds : u<15 ∧ 4≤u ∧ u<n := by dsimp [u]; omega
      have inverse : n-1-u=x := by dsimp [u]; omega
      have first := SW u bounds.1 y hy
      have second := NE y hy u bounds.1
      simp [frame,coordinate,bounds.2.2,inverse] at first second
      refine ⟨fun hit => pattern_outside bounds.2.1 (first.mp hit),?_⟩
      intro hit
      have marked := second.mp hit
      unfold PentominoOrdinaryFrontier.pattern at marked
      omega
  rcases exception with rfl|rfl
  · apply exceptional_rectangle (by omega) pack
    intro x hx y hy
    by_cases localX : x<15
    · have h := near x localX y hy
      rw [corner146] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      exact h.trans (by unfold PentominoOddException.profile; omega)
    · exact iff_of_false (strips x (by omega) hx y hy).1 (by unfold PentominoOddException.profile; omega)
  · apply exceptional_rectangle (by omega) (transpose_packing pack)
    intro x hx y hy
    rw [transposed_defect]
    by_cases localX : x<15
    · have h := near y hy x localX
      rw [corner87] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      exact h.trans (by unfold PentominoOddException.profile; omega)
    · exact iff_of_false (strips x (by omega) hx y hy).2 (by unfold PentominoOddException.profile; omega)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.impossible_exceptions
