import SaturatedStarOrder

noncomputable section
namespace Erdos132.SaturatedDiameterStar

open Finset Erdos132.TwoRadiusDiameterObservers

/-- Each value of the common palette occurs once on either margin of an
oriented saturated row family. -/
private theorem image_eq {k : ℕ} (P : Finset ℝ) (size : P.card=k) (f : Fin k→ℝ)
    (inj : Function.Injective f) (mem : ∀ i,f i∈P) : univ.image f=P := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  · rw [Finset.card_image_of_injective _ inj,size]
    simp

private theorem rank_eq {k : ℕ} (P : Finset ℝ) {f g : Fin k→ℝ}
    (fi : Function.Injective f) (gi : Function.Injective g)
    (fc : univ.image f=P) (gc : univ.image g=P)
    (order : ∀ i j,f i<f j ↔ g j<g i) (i : Fin k) :
    (P.filter (fun x => x<f i)).card=(P.filter (fun y => g i<y)).card := by
  classical
  let I := univ.filter (fun j : Fin k => f j<f i)
  have leq : I.image f=P.filter (fun x => x<f i) := by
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
  have req : I.image g=P.filter (fun y => g i<y) := by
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

private theorem strict_rank (P : Finset ℝ) {x y : ℝ} (hy : y∈P) (lt : x<y) :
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

private theorem same_upper {p q : Point} (py : 0<p.2) (qy : 0<q.2)
    (l : leftRange p=leftRange q) (r : rightRange p=rightRange q) : p=q := by
  dsimp [leftRange,rightRange,squareDist,leftPin,rightPin] at l r
  have ex : p.1=q.1 := by nlinarith only [l,r]
  rw [ex] at l
  have sq : p.2^2=q.2^2 := by nlinarith only [l]
  have ey : p.2=q.2 := by
    have prod : (p.2-q.2)*(p.2+q.2)=0 := by nlinarith only [sq]
    rcases mul_eq_zero.mp prod with yes | no <;> linarith
  exact Prod.ext ex ey

/-- Two equally sized upper row sets with the same complete left and right
palette are identical, because their two ranges have opposite strict orders. -/
theorem same_rows {k : ℕ} {u m v n : Fin k→Point} (U : Facing u m) (V : Facing v n)
    (P : Finset ℝ) (size : P.card=k)
    (uf : ∀i,leftRange (u i)∈P) (ug : ∀i,rightRange (u i)∈P)
    (vf : ∀i,leftRange (v i)∈P) (vg : ∀i,rightRange (v i)∈P)
    (i : Fin k) : ∃ j,u i=v j := by
  classical
  have uf' := image_eq P size _ U.left_inj uf
  have ug' := image_eq P size _ U.right_inj ug
  have vf' := image_eq P size _ V.left_inj vf
  have vg' := image_eq P size _ V.right_inj vg
  obtain ⟨j,_,l⟩ := mem_image.mp (vf'.symm ▸ uf i)
  have rU := rank_eq P U.left_inj U.right_inj uf' ug' U.opposite_orders i
  have rV := rank_eq P V.left_inj V.right_inj vf' vg' V.opposite_orders j
  rw [l] at rV
  have eq := rU.symm.trans rV
  have right : rightRange (u i)=rightRange (v j) := by
    rcases lt_trichotomy (rightRange (u i)) (rightRange (v j)) with a | a | a
    · exact ((strict_rank P (vg j) a).ne eq.symm).elim
    · exact a
    · exact ((strict_rank P (ug i) a).ne eq).elim
  exact ⟨j,same_upper (U.up i) (V.up j) l.symm right⟩

end Erdos132.SaturatedDiameterStar

#print axioms Erdos132.SaturatedDiameterStar.same_rows
