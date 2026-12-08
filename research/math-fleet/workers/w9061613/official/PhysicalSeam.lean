import ReflectActive
import FrontierPaths
namespace PentominoPhysical
open PentominoOrdinaryFrontier (farCandidates actual_partner)

/-- Two complementary sweeps of the same packing agree on each registered
board row at the seam: every mandatory bit occurs and no buffer bit collides. -/
theorem physical_seam_row {n d k f row opposite : Nat} (active : Slot n → Prop)
    (width : n=k+f+2) (mirror : row+opposite+1=n)
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r)
    (filled : ∀ y<d, ∃ q, active q ∧ (row,y)∈footprint q) :
    let a := rowMask (d+2) row (earlier active d k)
    let b := rowMask (d+2) opposite (earlier (reflectedActive active) d f)
    a &&& b=0 ∧ (a ||| b) &&& (2^d-1)=2^d-1 := by
  classical
  let L := earlier active d k
  let R := fun p => earlier (reflectedActive active) d f (flipPoint n p)
  have same : rowMask (d+2) opposite (earlier (reflectedActive active) d f) =
      rowMask (d+2) row R := by
    have x : n-1-row=opposite := by omega
    simp [rowMask,R,flipPoint,x]
  dsimp only
  rw [same]
  constructor
  · apply rowMask_disjoint
    rintro y ⟨q,hq,qi,_,hp⟩ right
    have onBoard := footprint_in_board hp
    obtain ⟨r,hr,ri,_,hrp⟩ :=
      (reflected_earlier (d:=d) active width (row,y) onBoard.1 onBoard.2).mp right
    have eq := unique (row,y) q r hq hr hp hrp
    subst r
    omega
  · apply Nat.eq_of_testBit_eq
    intro y
    by_cases hy : y<d
    · have w : y<d+2 := by omega
      obtain ⟨q,hq,hp⟩ := filled y hy
      have yc := (column_bounds hp).1
      change q.2.1.val≤y at yc
      have split : L (row,y) ∨ R (row,y) := by
        by_cases early : q.1.val<k
        · exact Or.inl ⟨q,hq,early,by omega,hp⟩
        · have b := footprint_in_board hp
          exact Or.inr ((reflected_earlier (d:=d) active width (row,y) b.1 b.2).mpr
            ⟨q,hq,by omega,by omega,hp⟩)
      rcases split with left|right
      · have bit := (rowMask_bit (d+2) row y L).mpr ⟨w,left⟩
        change (rowMask (d+2) row (earlier active d k)).testBit y=true at bit
        simp [bit,Nat.testBit_two_pow_sub_one,hy]
      · have bit := (rowMask_bit (d+2) row y R).mpr ⟨w,right⟩
        simp [bit,Nat.testBit_two_pow_sub_one,hy]
    · simp [Nat.testBit_two_pow_sub_one,hy]

theorem physical_far {n d k f : Nat} (active : Slot n → Prop) (width : n=k+f+2)
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r)
    (clean : ∀ x, x=k ∨ x=k+1 → ∀ y<d, ∃ q, active q ∧ (x,y)∈footprint q) :
    physicalFront (reflectedActive active) d f ∈ farCandidates d (physicalFront active d k) := by
  have seam0 := physical_seam_row active width (row:=k+1) (opposite:=f)
    (by omega) unique (clean (k+1) (Or.inr rfl))
  have seam1 := physical_seam_row active width (row:=k) (opposite:=f+1)
    (by omega) unique (clean k (Or.inl rfl))
  have near := decode_front (d:=d) (k:=k) active
  have bounded (r : Nat) : rowMask (d+2) r (earlier (reflectedActive active) d f)/2^d<4 := by
    have b := rowMask_lt (d+2) r (earlier (reflectedActive active) d f)
    have positive := Nat.two_pow_pos d
    rw [Nat.div_lt_iff_lt_mul positive]
    simpa [Nat.pow_add,Nat.mul_comm] using b
  exact actual_partner d _ _ _ _ _ near.1 near.2 (bounded f) (bounded (f+1))
    seam0.1 seam1.1 seam0.2 seam1.2

end PentominoPhysical
#print axioms PentominoPhysical.physical_seam_row
#print axioms PentominoPhysical.physical_far
