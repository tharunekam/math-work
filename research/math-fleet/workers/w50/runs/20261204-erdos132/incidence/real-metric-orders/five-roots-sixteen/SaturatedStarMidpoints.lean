import SaturatedStarRanks

noncomputable section
namespace Erdos132.SaturatedDiameterStar
open Finset Erdos132.TwoRadiusDiameterObservers

theorem turn_involution (p : Point) : turn (turn p)=p := by
  rcases p with ⟨x,y⟩
  simp [turn]
private theorem turn_inj : Function.Injective turn := fun p q h => by
  simpa only [turn_involution] using congrArg turn h
private theorem turn_norm (p : Point) : normSq (turn p)=normSq p := by
  dsimp [normSq,turn]
  ring
private theorem antipode_dist (p : Point) : squareDist (turn p) p=4*normSq p := by
  dsimp [normSq,turn,squareDist]
  ring

private theorem swap_facing {k : ℕ} {u m : Fin k→Point} (U : Facing u m)
    (mi : Function.Injective m) (edge : ∀i,squareDist (u i) (m i)=1)
    (cap : ∀i j,squareDist (u i) (m j)≤1) :
    Facing (fun i=>turn (m i)) (fun i=>turn (u i)) := by
  refine ⟨?_,?_,?_,?_,turn_inj.comp mi,?_⟩
  · intro i
    change -1/2 < -(m i).1 ∧ -(m i).1 < 1/2
    constructor <;> linarith [(U.mates i).1,(U.mates i).2]
  · intro i
    change -1/2 < -(u i).1 ∧ -(u i).1 < 1/2
    constructor <;> linarith [(U.lens i).1,(U.lens i).2]
  · exact fun i=>neg_pos.mpr (U.down i)
  · exact fun i=>neg_neg_of_pos (U.up i)
  · intro i j
    rw [turn_square,turn_square,square_comm (m i) (u j),square_comm (m j) (u j),edge]
    exact cap j i

/-- Each of the original matched diameters is an antipodal pair about the
midpoint of the pins, even if the candidate palette contains extraneous data. -/
theorem antipodal {k : ℕ} {u m : Fin k→Point} (U : Facing u m)
    (mi : Function.Injective m) (edge : ∀i,squareDist (u i) (m i)=1)
    (cap : ∀i j,squareDist (u i) (m j)≤1)
    (P : Finset ℝ) (size : P.card≤k)
    (ul : ∀i,leftRange (u i)∈P) (ur : ∀i,rightRange (u i)∈P)
    (ml : ∀i,leftRange (m i)∈P) (mr : ∀i,rightRange (m i)∈P)
    (i : Fin k) : m i=turn (u i) := by
  classical
  have sub : (univ.image (fun j=>leftRange (u j)))⊆P := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ul j
  have count := Finset.card_le_card sub
  rw [card_image_of_injective _ U.left_inj] at count
  have eq : P.card=k := le_antisymm size (by simpa using count)
  have V := swap_facing U mi edge cap
  have vl (j) : leftRange (turn (m j))∈P := by simpa only [turn_left] using mr j
  have vr (j) : rightRange (turn (m j))∈P := by simpa only [turn_right] using ml j
  obtain ⟨j,hj⟩ := same_rows U V P eq ul ur vl vr i
  have upper : 4*normSq (u i)≤1 := by
    rw [hj,turn_norm]
    have d := cap i j
    rwa [hj,antipode_dist] at d
  obtain ⟨l,hl⟩ := same_rows V U P eq vl vr ul ur i
  have lower : 4*normSq (m i)≤1 := by
    have d := cap l i
    rwa [←hl,antipode_dist] at d
  have dia := edge i
  dsimp [normSq,squareDist] at upper lower dia
  have zero : ((m i).1+(u i).1)^2+((m i).2+(u i).2)^2≤0 := by
    nlinarith only [upper,lower,dia]
  have xx0 : ((m i).1+(u i).1)^2=0 := by
    linarith only [zero,sq_nonneg ((m i).2+(u i).2),sq_nonneg ((m i).1+(u i).1)]
  have yy0 : ((m i).2+(u i).2)^2=0 := by
    linarith only [zero,sq_nonneg ((m i).1+(u i).1),sq_nonneg ((m i).2+(u i).2)]
  have xx : (m i).1+(u i).1=0 := by simpa using xx0
  have yy : (m i).2+(u i).2=0 := by simpa using yy0
  exact Prod.ext (by change (m i).1=-(u i).1; linarith) (by change (m i).2=-(u i).2; linarith)

end Erdos132.SaturatedDiameterStar

#print axioms Erdos132.SaturatedDiameterStar.antipodal
