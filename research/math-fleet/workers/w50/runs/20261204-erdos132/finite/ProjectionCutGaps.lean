import ProjectionRankBarrier
import ProjectionSweepTraceMass

namespace Erdos132.ProjectionCutGaps
open Finset
open Erdos132.ProjectionRankBarrier
open Erdos132.ProjectionSweepCut
open scoped Classical

private theorem depth_le {n : ℕ} {α : Type*} (P : ℕ → Fin n ≃ α) {m : ℕ} (inner : m < n) (i : ℕ) :
    transition P m i ≤ m := by
  have sub : exits (P i) (P (i+1)) m ⊆ leftSites (P i) m := fun _ h => (mem_sdiff.mp h).1
  exact (card_le_card sub).trans (leftSites_card _ inner).le

/-- Different event indices have at most one site in common at any prescribed
two event levels. This is the only geometric input to the separation bound. -/
theorem separation {α β : Type*} [LinearOrder β] {n m D : ℕ}
    (P : ℕ → Fin n ≃ α) (key : ℕ → α → β)
    (sorted : ∀ e, e < D → Monotone (fun j => key e (P e j)) ∧
      Monotone (fun j => key e (P (e+1) j)))
    (independent : ∀ a b, a < D → b < D → a≠b → ∀ x y,
      key a x=key a y → key b x=key b y → x=y)
    (positive : 0 < m) (half : 2*m ≤ n)
    {i j : ℕ} (ij : i < j) (last : j < D)
    (pi : 0 < transition P m i) (pj : 0 < transition P m j) :
    transition P m i+transition P m j ≤ j-i := by
  classical
  let u := transition P m i
  let v := transition P m j
  have inside : m < n := by omega
  have ui : u ≤ m := depth_le P inside i
  have vj : v ≤ m := depth_le P inside j
  have first := sorted i (by omega)
  have final := sorted j last
  obtain ⟨b,src⟩ := protected_center_on_both_sides (key i) first.1 first.2 m (card_pos.mp pi)
  obtain ⟨c,dst⟩ := protected_center_on_both_sides (key j) final.1 final.2 m (card_pos.mp pj)
  let L := fun x => key i x=b
  let M := fun x => key j x=c
  have fromLeft : Center (P (i+1)) L m u := fun rk a z => (src rk a z).2
  have fromRight : Center (P j) M m v := fun rk a z => (dst rk a z).1
  change u+v ≤ j-i
  by_contra! short
  let t := max (i+1) (j+1-v)
  have lloc : i+1 ≤ t := le_max_left _ _
  have rloc : j+1-v ≤ t := le_max_right _ _
  have pu : 0 < u := pi
  have pv : 0 < v := pj
  have lim : t ≤ j := max_le (by omega) (by omega)
  have near : t-(i+1) < u := by dsimp [t]; omega
  have close : j-t < v := by omega
  have left : Center (P t) L m (u-(t-(i+1))) := by
    let path := fun h => P (i+1+h)
    have start : Center (path 0) L m u := by simpa [path] using fromLeft
    have endpt := advance (P := path) (h := t-(i+1)) start near.le (by
      intro h hh r size protect
      let e := i+1+h
      have time : e < D := by dsimp [e]; omega
      have distinct : i≠e := by dsimp [e]; omega
      have sortedAt :=  sorted e time
      change Center (P e) L m (r+1) at protect
      change Center (P (i+1+(h+1))) L m r
      have align : i+1+(h+1)=e+1 := by dsimp [e]; omega
      rw [align]
      exact shrink (P e) (P (e+1)) L (key e) sortedAt.1 sortedAt.2
        (fun x y hx hy tied => independent i e (by omega) time distinct x y (hx.trans hy.symm) tied)
        (by omega) (by omega) protect)
    have arrive : i+1+(t-(i+1))=t := by omega
    simpa only [path,arrive] using endpt
  have right : Center (P t) M m (v-(j-t)) := by
    let path := fun h => P (j-h)
    have start : Center (path 0) M m v := by simpa [path] using fromRight
    have endpt := advance (P := path) (h := j-t) start close.le (by
      intro h hh r size protect
      let e := j-(h+1)
      have prev : j-h=e+1 := by dsimp [e]; omega
      have time : e < D := by dsimp [e]; omega
      have distinct : j≠e := by dsimp [e]; omega
      have sortedAt :=  sorted e time
      change Center (P (j-h)) M m (r+1) at protect
      rw [prev] at protect
      exact shrink (P (e+1)) (P e) M (key e) sortedAt.2 sortedAt.1
        (fun x y hx hy tied => independent j e last time distinct x y (hx.trans hy.symm) tied)
        (by omega) (by omega) protect)
    have arrive : j-(j-t)=t := by omega
    simpa only [path,arrive] using endpt
  exact incompatible positive inside (by omega) (by omega) left right
    (fun x y lx ly mx my => independent i j (by omega) last ij.ne x y (lx.trans ly.symm) (mx.trans my.symm))

end Erdos132.ProjectionCutGaps

#print axioms Erdos132.ProjectionCutGaps.separation
