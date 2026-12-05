import RankOneMiddle

namespace Erdos132.DiametralFlanks
open Erdos132.RankOneInner (Plane)
open Erdos132.RankOneMiddle (det)
open OMA.R_erdos_132_R2 (dist_sq_coords)

private noncomputable def axial (u w v : Plane) : ℝ :=
  (w.ofLp 0 - u.ofLp 0) * (v.ofLp 0 - u.ofLp 0) +
  (w.ofLp 1 - u.ofLp 1) * (v.ofLp 1 - u.ofLp 1)

private theorem polar (u w v : Plane) :
    2 * axial u w v = dist u w ^ 2 + dist u v ^ 2 - dist w v ^ 2 := by
  simp only [axial, dist_sq_coords]
  ring

private theorem metric (u w x y : Plane) :
    (axial u w x - axial u w y)^2 + (det u w x - det u w y)^2 =
      dist u w ^ 2 * dist x y ^ 2 := by
  simp only [axial, det, dist_sq_coords]
  ring

private theorem norm (u w v : Plane) :
    (axial u w v)^2 + (det u w v)^2 = dist u w ^ 2 * dist u v ^ 2 := by
  simp only [axial, det, dist_sq_coords]
  ring

private theorem oriented (u w b x : Plane) :
    dist u w ^ 2 * det u b x =
      axial u w b * det u w x - det u w b * axial u w x := by
  simp only [axial, det, dist_sq_coords]
  ring

/-- Two red flanks on the blue circle about u are on opposite sides of the ray
towards a site b that is blue to both ends of the diameter u--w. -/
theorem separate {u w b x y : Plane} {d D : ℝ} (hd : 0 < d) (hD : d < D)
    (huw : dist u w = D) (hub : dist u b = d) (hwb : dist w b = d)
    (hux : dist u x = d) (huy : dist u y = d) (hwx : dist w x = D)
    (hwy : dist w y = D) (hxy : x ≠ y) :
    det u b x * det u b y < 0 := by
  let R := D^2
  let s := d^2
  let B := axial u w b
  let A := axial u w x
  let T := det u w b
  let V := det u w x
  have s_pos : 0 < s := sq_pos_of_pos hd
  have R_pos : 0 < R := sq_pos_of_pos (hd.trans hD)
  have s_lt : s < R := (sq_lt_sq₀ hd.le (hd.trans hD).le).mpr hD
  have pB : 2*B = R := by simpa [B, R, huw, hub, hwb] using polar u w b
  have pA : 2*A = s := by
    have h := polar u w x
    rw [huw, hux, hwx] at h
    dsimp [A, s]
    linarith only [h]
  have xeq : axial u w y = A := by
    have h := polar u w y
    rw [huw, huy, hwy] at h
    change 2*A = d^2 at pA
    linarith only [h, pA]
  have nb : B^2 + T^2 = R*s := by simpa [B, T, R, s, huw, hub] using norm u w b
  have nx : A^2 + V^2 = R*s := by simpa [A, V, R, s, huw, hux] using norm u w x
  have ny : A^2 + (det u w y)^2 = R*s := by simpa [xeq, R, s, huw, huy] using norm u w y
  have dy : det u w y ≠ V := by
    intro eqn
    have h := metric u w x y
    change (A - axial u w y)^2 + (V - det u w y)^2 = dist u w ^ 2 * dist x y ^ 2 at h
    rw [xeq, eqn, sub_self, sub_self, huw] at h
    have pos := mul_pos R_pos (sq_pos_of_pos (dist_pos.mpr hxy))
    change 0 < D^2 * dist x y ^ 2 at pos
    linarith only [h, pos]
  have yeq : det u w y = -V := by
    have f : (det u w y - V) * (det u w y + V) = 0 := by nlinarith only [nx, ny]
    rcases mul_eq_zero.mp f with first | second
    · exact False.elim (dy (sub_eq_zero.mp first))
    · linarith only [second]
  have order : A^2 < B^2 := (sq_lt_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have ox : R * det u b x = B*V - T*A := by
    simpa [R, B, V, T, A, huw] using oriented u w b x
  have oy : R * det u b y = B*(-V) - T*A := by
    simpa [R, B, T, huw, xeq, yeq] using oriented u w b y
  have identity : R^2 * (det u b x * det u b y) = (R*s) * (A^2 - B^2) := by
    calc _ = (R*det u b x) * (R*det u b y) := by ring
      _ = (B*V-T*A) * (B*(-V)-T*A) := by rw [ox, oy]
      _ = (R*s) * (A^2-B^2) := by linear_combination A^2 * nb - B^2 * nx
  have neg := mul_neg_of_pos_of_neg (mul_pos R_pos s_pos) (sub_neg.mpr order)
  by_contra! h
  linarith only [identity, neg, mul_nonneg (sq_nonneg R) h]

#print axioms Erdos132.DiametralFlanks.separate
end Erdos132.DiametralFlanks
