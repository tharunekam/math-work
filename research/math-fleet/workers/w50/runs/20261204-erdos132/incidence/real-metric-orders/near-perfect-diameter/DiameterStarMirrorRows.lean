import SaturatedStarMidpoints

noncomputable section
namespace Erdos132.SaturatedDiameterStar
open Finset Erdos132.TwoRadiusDiameterObservers
open scoped Classical

private theorem margin_rank {k : ℕ} (L R : Finset ℝ) {f g : Fin k→ℝ}
    (fi : Function.Injective f) (gi : Function.Injective g)
    (fc : univ.image f=L) (gc : univ.image g=R)
    (order : ∀ i j,f i<f j ↔ g j<g i) (i : Fin k) :
    (L.filter (fun x => x<f i)).card=(R.filter (fun y => g i<y)).card := by
  classical
  let I := univ.filter (fun j : Fin k => f j<f i)
  have leq : I.image f=L.filter (fun x => x<f i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨fc ▸ mem_image.mpr ⟨j,mem_univ j,rfl⟩,(mem_filter.mp hj).2⟩
    · intro hx
      obtain ⟨p,lt⟩ := mem_filter.mp hx
      rw [←fc] at p
      obtain ⟨j,_,rfl⟩ := mem_image.mp p
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,lt⟩,rfl⟩
  have req : I.image g=R.filter (fun y => g i<y) := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨gc ▸ mem_image.mpr ⟨j,mem_univ j,rfl⟩,
        (order j i).mp (mem_filter.mp hj).2⟩
    · intro hy
      obtain ⟨p,lt⟩ := mem_filter.mp hy
      rw [←gc] at p
      obtain ⟨j,_,rfl⟩ := mem_image.mp p
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,(order j i).mpr lt⟩,rfl⟩
  rw [←leq,←req,card_image_of_injective _ fi,card_image_of_injective _ gi]

private theorem margin_strict_rank (P : Finset ℝ) {x y : ℝ} (hy : y∈P) (lt : x<y) :
    (P.filter (fun z => y<z)).card < (P.filter (fun z => x<z)).card := by
  classical
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨h,l⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h,lt.trans l⟩
  · intro rev
    have fy : y∈P.filter (fun z=>x<z) := mem_filter.mpr ⟨hy,lt⟩
    exact (lt_irrefl y) (mem_filter.mp (rev fy)).2

private theorem point_of_margins {p q : Point} (py : 0<p.2) (qy : 0<q.2)
    (l : leftRange p=leftRange q) (r : rightRange p=rightRange q) : p=q := by
  dsimp [leftRange,rightRange,squareDist,leftPin,rightPin] at l r
  have ex : p.1=q.1 := by nlinarith only [l,r]
  rw [ex] at l
  have sq : p.2^2=q.2^2 := by nlinarith only [l]
  have ey : p.2=q.2 := by
    have prod : (p.2-q.2)*(p.2+q.2)=0 := by nlinarith only [sq]
    rcases mul_eq_zero.mp prod with yes | no <;> linarith
  exact Prod.ext ex ey

/-- An ordered upper chain is uniquely specified by its two separate distance
sets. The left and right sets need not be the same. -/
theorem rows_of_separate_margins {k : ℕ} {u m v n : Fin k→Point}
    (U : Facing u m) (V : Facing v n)
    (left : univ.image (fun i=>leftRange (u i))=univ.image (fun i=>leftRange (v i)))
    (right : univ.image (fun i=>rightRange (u i))=univ.image (fun i=>rightRange (v i)))
    (i : Fin k) : ∃j,u i=v j := by
  classical
  let L := univ.image (fun i=>leftRange (v i))
  let R := univ.image (fun i=>rightRange (v i))
  have li : leftRange (u i)∈L := left ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,eqL⟩ := mem_image.mp li
  have ui := margin_rank L R U.left_inj U.right_inj left right U.opposite_orders i
  have vj := margin_rank L R V.left_inj V.right_inj rfl rfl V.opposite_orders j
  rw [eqL] at vj
  have eq := ui.symm.trans vj
  have um : rightRange (u i)∈R := right ▸ mem_image_of_mem _ (mem_univ i)
  have vm : rightRange (v j)∈R := mem_image_of_mem _ (mem_univ j)
  have eqR : rightRange (u i)=rightRange (v j) := by
    rcases lt_trichotomy (rightRange (u i)) (rightRange (v j)) with h|h|h
    · exact ((margin_strict_rank R vm h).ne eq.symm).elim
    · exact h
    · exact ((margin_strict_rank R um h).ne eq).elim
  exact ⟨j,point_of_margins (U.up i) (V.up j) eqL.symm eqR⟩

private theorem turn_facing {k : ℕ} {u m : Fin k→Point} (U : Facing u m)
    (mi : Function.Injective m) (edge : ∀i,squareDist (u i) (m i)=1)
    (cap : ∀i j,squareDist (u i) (m j)≤1) :
    Facing (fun i=>turn (m i)) (fun i=>turn (u i)) := by
  refine ⟨?_,?_,?_,?_,(fun i j h => mi (by simpa only [turn_involution] using congrArg turn h)),?_⟩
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

/-- Reflection in the line of the distinguished physical diameter. -/
def acrossDiameter (p : Point) : Point := mirror (turn p)

theorem across_left (p : Point) : leftRange (acrossDiameter p)=leftRange p := by
  rw [acrossDiameter,mirror_left,turn_right]

theorem across_right (p : Point) : rightRange (acrossDiameter p)=rightRange p := by
  dsimp [acrossDiameter,rightRange,mirror,turn,squareDist,rightPin]
  ring

theorem across_twice (p : Point) : acrossDiameter (acrossDiameter p)=p := by
  rcases p with ⟨x,y⟩
  simp [acrossDiameter,mirror,turn]

/-- If both sides use the same set of left distances and the same set of
right distances, the physical matching endpoints reflect across the diameter
line even when the left and right palettes differ. -/
theorem mirror_rows_of_balanced_margins {k : ℕ} {u m : Fin k→Point}
    (U : Facing u m) (mi : Function.Injective m) (edge : ∀i,squareDist (u i) (m i)=1)
    (cap : ∀i j,squareDist (u i) (m j)≤1)
    (left : univ.image (fun i=>leftRange (u i))=univ.image (fun i=>leftRange (m i)))
    (right : univ.image (fun i=>rightRange (u i))=univ.image (fun i=>rightRange (m i))) :
    (∀i,∃j,acrossDiameter (u i)=m j) ∧ (∀i,∃j,acrossDiameter (m i)=u j) := by
  classical
  have W := (turn_facing U mi edge cap).mirrored
  change Facing (fun i=>acrossDiameter (m i)) (fun i=>acrossDiameter (u i)) at W
  have l : univ.image (fun i=>leftRange (u i))=univ.image (fun i=>leftRange (acrossDiameter (m i))) := by
    simpa only [across_left] using left
  have r : univ.image (fun i=>rightRange (u i))=univ.image (fun i=>rightRange (acrossDiameter (m i))) := by
    simpa only [across_right] using right
  constructor
  · intro i
    obtain ⟨j,h⟩ := rows_of_separate_margins U W l r i
    exact ⟨j,by simpa only [across_twice] using congrArg acrossDiameter h⟩
  · exact rows_of_separate_margins W U l.symm r.symm

/-- Each side has k distinct readings at each pin. A separate palette of at
most k values at each pin therefore suffices for reflection across the pin axis. -/
theorem mirror_rows_of_separate_palettes {k : ℕ} {u m : Fin k→Point}
    (U : Facing u m) (mi : Function.Injective m) (edge : ∀i,squareDist (u i) (m i)=1)
    (cap : ∀i j,squareDist (u i) (m j)≤1)
    (L R : Finset ℝ) (lc : L.card≤k) (rc : R.card≤k)
    (ul : ∀i,leftRange (u i)∈L) (ur : ∀i,rightRange (u i)∈R)
    (ml : ∀i,leftRange (m i)∈L) (mr : ∀i,rightRange (m i)∈R) :
    (∀i,∃j,acrossDiameter (u i)=m j) ∧ (∀i,∃j,acrossDiameter (m i)=u j) := by
  classical
  have W := (turn_facing U mi edge cap).mirrored
  change Facing (fun i=>acrossDiameter (m i)) (fun i=>acrossDiameter (u i)) at W
  have li : Function.Injective (fun i=>leftRange (m i)) := by simpa only [across_left] using W.left_inj
  have ri : Function.Injective (fun i=>rightRange (m i)) := by simpa only [across_right] using W.right_inj
  have full (B : Finset ℝ) (bs : B.card≤k) (f : Fin k→ℝ) (one : Function.Injective f) (mem : ∀i,f i∈B) :
      univ.image f=B := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem i
    · rw [card_image_of_injective _ one,card_univ,Fintype.card_fin]
      exact bs
  exact mirror_rows_of_balanced_margins U mi edge cap
    ((full L lc _ U.left_inj ul).trans (full L lc _ li ml).symm)
    ((full R rc _ U.right_inj ur).trans (full R rc _ ri mr).symm)

end Erdos132.SaturatedDiameterStar
#print axioms Erdos132.SaturatedDiameterStar.rows_of_separate_margins
#print axioms Erdos132.SaturatedDiameterStar.mirror_rows_of_balanced_margins
#print axioms Erdos132.SaturatedDiameterStar.mirror_rows_of_separate_palettes
