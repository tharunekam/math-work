import WilsonHalfIndex
import WilsonLatticeReflection

namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

def edgeSide {l : ℕ+} (h : ℕ) (t : Axis) (x : Site l) (i : Axis) : Side :=
  if i=t then timeSide h (x t).val else siteSide h (x t).val

def plaquetteSide {l : ℕ+} (h : ℕ) (t : Axis) (x : Site l) (i j : Axis) : Side :=
  if i=t ∨ j=t then timeSide h (x t).val else siteSide h (x t).val

private theorem self_compatible (e : Side) : Compatible e e := Or.inr rfl

theorem first_edge_compatible {l : ℕ+} (h : ℕ) (t : Axis) (x : Site l) (i j : Axis) :
    Compatible (edgeSide h t x i) (plaquetteSide h t x i j) := by
  by_cases hi : i=t
  · simp only [edgeSide,plaquetteSide,if_pos hi,if_pos (Or.inl hi),self_compatible]
  · by_cases hj : j=t
    · simpa only [edgeSide,plaquetteSide,if_neg hi,if_pos (Or.inr hj)] using bottom_compatible h (x t).val
    · simp only [edgeSide,plaquetteSide,if_neg hi,if_neg (not_or.mpr ⟨hi,hj⟩),self_compatible]

theorem next_edge_compatible {l : ℕ+} {h : ℕ} (positive : 0 < h) (even : l.val=2*h)
    (t : Axis) (x : Site l) (i j : Axis) (ij : i ≠ j) :
    Compatible (edgeSide h t (x+Pi.single i 1) j) (plaquetteSide h t x i j) := by
  by_cases hi : i=t
  · subst i
    simpa only [edgeSide,plaquetteSide,if_neg ij.symm,if_pos (Or.inl rfl),Pi.add_apply,Pi.single_eq_same]
      using top_compatible positive even (x t)
  · have same : (x+Pi.single i 1) t = x t := by simp [Pi.add_apply,Pi.single_eq_of_ne hi.symm]
    have hs := first_edge_compatible h t x j i
    simpa only [edgeSide,plaquetteSide,same,or_comm] using hs

theorem reflected_edge_side {l : ℕ+} {h : ℕ} (positive : 0 < h) (even : l.val=2*h)
    (t : Axis) (x : Site l) (i : Axis) :
    edgeSide h t (if i=t then corner t x else reflected t x) i = (edgeSide h t x i).opposite := by
  by_cases e : i=t
  · subst i
    simpa only [edgeSide,if_pos rfl,corner,reflected,Pi.sub_apply,Pi.single_eq_same] using
      complement_time positive even (x t)
  · simpa only [edgeSide,if_neg e,reflected,if_pos rfl] using complement_site positive even (x t)

theorem reflected_cell_side {l : ℕ+} {h : ℕ} (positive : 0 < h) (even : l.val=2*h)
    (t : Axis) (p : Site l × Directions) :
    plaquetteSide h t (cell t p).1 p.2.1.1 p.2.1.2 =
      (plaquetteSide h t p.1 p.2.1.1 p.2.1.2).opposite := by
  rcases p with ⟨x,⟨⟨i,j⟩,ij⟩⟩
  by_cases ht : i=t ∨ j=t
  · simpa only [cell,plaquetteSide,if_pos ht,corner,reflected,if_pos rfl,Pi.sub_apply,Pi.single_eq_same] using
      complement_time positive even (x t)
  · simpa only [cell,plaquetteSide,if_neg ht,reflected,if_pos rfl] using complement_site positive even (x t)

theorem boundary_link_fixed {g : GaugeGroup} {l : ℕ+} {h : ℕ} (positive : 0 < h) (even : l.val=2*h)
    (t : Axis) (U : Configuration g l) (x : Site l) (i : Axis) (bd : edgeSide h t x i = .fixed) :
    reflectConfig t U (x,i) = U (x,i) := by
  by_cases hi : i=t
  · simp only [edgeSide,if_pos hi,timeSide] at bd
    split at bd <;> contradiction
  · have z : -x t=x t := fixed_reflection positive even (x t) (by simpa only [edgeSide,if_neg hi] using bd)
    have eq : reflected t x=x := by
      funext k
      by_cases hk : k=t
      · subst k
        simpa [reflected] using z
      · simp [reflected,hk]
    simp only [reflectConfig,if_neg hi,eq]

theorem plaquette_local {g : GaugeGroup} {l : ℕ+} {h : ℕ} (positive : 0 < h) (even : l.val=2*h)
    (t : Axis) (U V : Configuration g l) (x : Site l) (i j : Axis) (ij : i ≠ j)
    (agree : ∀ y k, Compatible (edgeSide h t y k) (plaquetteSide h t x i j) → U (y,k) = V (y,k)) :
    plaquette U x i j = plaquette V x i j := by
  have left := first_edge_compatible h t x i j
  have right := first_edge_compatible h t x j i
  have top := next_edge_compatible positive even t x i j ij
  have far := next_edge_compatible positive even t x j i ij.symm
  simp only [plaquetteSide,or_comm (a := j=t) (b := i=t)] at right far
  unfold plaquette
  rw [agree x i left,agree _ j top,agree _ i far,agree x j right]

end W9061591.WilsonReflection
