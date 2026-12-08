import BinaryMatchingMetric
namespace Erdos132.BinaryMatching
open Erdos132.PlanarGram

private theorem goodDen (m : Model) (g : Mask) (i j k : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    norm m (den m (side m g i j) (side m g i k) (side m g j k))≠0 := by
  simpa only [side,if_neg ij,if_neg ik,if_neg jk] using
    denominators m (g (edge i j)) (g (edge i k)) (g (edge j k))

/-- The direct physical transfer of the finite blocking certificate. The
four labeled pins and their four distinct mates are actual Euclidean sites.
Each mate's three spokes to the other pins carry their indicated binary code. -/
theorem physical_block (m : Model) (g : Mask) (w : Fin 4→Bits) (p z : Fin 4→Plane)
    (pins : ∀i j,sqDist (p i) (p j)=ev m (side m g i j))
    (spoke : ∀i j,sqDist (z i) (p (others i j))=ev m (tag m (w i j)))
    (separate : ∀i j,z i≠p j)
    (across : ∀i j,i≠j→sqDist (z i) (z j)=1 ∨ sqDist (z i) (z j)=ev m (ratio m))
    (within : ∀i j,sqDist (z i) (p i)=sqDist (z j) (p j) ∨
      3*sqDist (z i) (p i)=sqDist (z j) (p j) ∨ sqDist (z i) (p i)=3*sqDist (z j) (p j)) : False := by
  classical
  let L := physical m (p 0) (p 1) (p 2)
  have zeroP : L zpt=p 0 := by simp [L,physical,zpt,place]
  have firstP : L e₁=p 1 := by simp [L,physical,e₁,place] <;> abel
  have secondP : L e₂=p 2 := by simp [L,physical,e₂,place] <;> abel
  have pinP (i : Fin 4) : L (pin m g i)=p i := by
    fin_cases i
    · exact zeroP
    · exact firstP
    · exact secondP
    · apply physical_coordinate m (p 0) (p 1) (p 2) zpt e₁ e₂ _ _ _ _ _ _ (p 3)
      · change sqDist (L zpt) (L e₁)=_
        rw [zeroP,firstP]; exact pins 0 1
      · change sqDist (L zpt) (L e₂)=_
        rw [zeroP,secondP]; exact pins 0 2
      · change sqDist (L e₁) (L e₂)=_
        rw [firstP,secondP]; exact pins 1 2
      · change sqDist (p 3) (L zpt)=_
        rw [zeroP,show sqDist (p 3) (p 0)=sqDist (p 0) (p 3) by simp only [sqDist,dist_comm (p 3) (p 0)]]
        exact pins 0 3
      · change sqDist (p 3) (L e₁)=_
        rw [firstP,show sqDist (p 3) (p 1)=sqDist (p 1) (p 3) by simp only [sqDist,dist_comm (p 3) (p 1)]]
        exact pins 1 3
      · change sqDist (p 3) (L e₂)=_
        rw [secondP,show sqDist (p 3) (p 2)=sqDist (p 2) (p 3) by simp only [sqDist,dist_comm (p 3) (p 2)]]
        exact pins 2 3
      · exact goodDen m g 0 1 2 (by decide) (by decide) (by decide)
  have mateP (i : Fin 4) : L (mate m g i (w i))=z i := by
    let a := others i 0
    let b := others i 1
    let c := others i 2
    apply physical_coordinate m (p 0) (p 1) (p 2) (pin m g a) (pin m g b) (pin m g c) _ _ _ _ _ _ (z i)
    · change sqDist (L (pin m g a)) (L (pin m g b))=_
      rw [pinP,pinP]; exact pins a b
    · change sqDist (L (pin m g a)) (L (pin m g c))=_
      rw [pinP,pinP]; exact pins a c
    · change sqDist (L (pin m g b)) (L (pin m g c))=_
      rw [pinP,pinP]; exact pins b c
    · change sqDist (z i) (L (pin m g a))=_
      rw [pinP]; exact spoke i 0
    · change sqDist (z i) (L (pin m g b))=_
      rw [pinP]; exact spoke i 1
    · change sqDist (z i) (L (pin m g c))=_
      rw [pinP]; exact spoke i 2
    · exact goodDen m g a b c ((others_inj i).ne (by decide)) ((others_inj i).ne (by decide))
        ((others_inj i).ne (by decide))
  have distEq (x y : P) : ev m (distN m g x y)=sqDist (L x) (L y) :=
    (physical_dist m g _ _ _ x y (pins 0 1) (pins 0 2) (pins 1 2)).symm
  have actual : pinOK m g=true := by
    apply List.all_eq_true.mpr
    intro i _
    apply agree_true
    rw [distEq,pinP,pinP]
    exact pins _ _
  have use (i : Fin 4) : w i∈candidates m g i := by
    apply List.mem_filter.mpr
    refine ⟨codes_all _,Bool.and_eq_true.mpr ⟨?_,?_⟩⟩
    · apply List.all_eq_true.mpr
      intro j _
      apply agree_true
      rw [distEq,pinP,mateP]
      simpa only [sqDist,dist_comm (p (others i j)) (z i)] using spoke i j
    · apply List.all_eq_true.mpr
      intro j _
      apply decide_eq_true
      intro e
      exact separate i j ((mateP i).symm.trans ((congrArg L e).trans (pinP j)))
  have pair (i j : Fin 4) (ne : i≠j) : compatible m g i j (w i) (w j)=true := by
    let a := mate m g i (w i)
    let b := mate m g j (w j)
    let u := distN m g a (pin m g i)
    let v := distN m g b (pin m g j)
    let d := distN m g a b
    have eu : ev m u=sqDist (z i) (p i) := by dsimp [u,a]; rw [distEq,mateP,pinP]
    have evv : ev m v=sqDist (z j) (p j) := by dsimp [v,b]; rw [distEq,mateP,pinP]
    have ed : ev m d=sqDist (z i) (z j) := by dsimp [d,a,b]; rw [distEq,mateP,mateP]
    have crossTest : (agree m d (num 1) || agree m d (ratio m))=true := by
      rcases across i j ne with h|h
      · have yes : agree m d (num 1)=true := agree_true (by simpa only [ev_num,Rat.cast_one] using ed.trans h)
        simp [yes]
      · have yes := agree_true (ed.trans h)
        simp [yes]
    have innerTest : (agree m u v || agree m (times m (num 3) u) v || agree m u (times m (num 3) v))=true := by
      rcases within i j with h|h|h
      · have yes := agree_true ((eu.trans h).trans evv.symm)
        simp [yes]
      · have yes : agree m (times m (num 3) u) v=true := agree_true (by simpa only [ev_times,ev_num,Rat.cast_ofNat,eu,evv] using h)
        simp [yes]
      · have yes : agree m u (times m (num 3) v)=true := agree_true (by simpa only [ev_times,ev_num,Rat.cast_ofNat,eu,evv] using h)
        simp [yes]
    exact Bool.and_eq_true.mpr ⟨crossTest,innerTest⟩
  have forbid := complete m g
  simp only [block,actual,Bool.not_true,Bool.false_or] at forbid
  have at1 := List.all_eq_true.mp (List.all_eq_true.mp forbid (w 0) (use 0)) (w 1) (use 1)
  simp only [pair 0 1 (by decide),Bool.not_true,Bool.false_or] at at1
  have at2 := List.all_eq_true.mp at1 (w 2) (use 2)
  simp only [pair 0 2 (by decide),pair 1 2 (by decide),Bool.true_and,Bool.not_true,Bool.false_or] at at2
  have at3 := List.all_eq_true.mp at2 (w 3) (use 3)
  simp [pair 0 3 (by decide),pair 1 3 (by decide),pair 2 3 (by decide)] at at3

#print axioms physical_block
end Erdos132.BinaryMatching
