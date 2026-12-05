import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Ring

namespace Erdos132.FieldTrilateration

/-- The Gram matrix has entries xx, xy, yy in a chosen two-vector basis. -/
structure Form (K : Type*) where
  xx : K
  xy : K
  yy : K

variable {K L : Type*} [Field K] [Field L]

def norm (g : Form K) (p : K × K) : K :=
  g.xx*p.1^2 + 2*g.xy*p.1*p.2 + g.yy*p.2^2

def difference (p q : K × K) : K × K := (p.1-q.1,p.2-q.2)
def distance (g : Form K) (p q : K × K) : K := norm g (difference p q)

def dual (g : Form K) (p : K × K) : K × K := (g.xx*p.1+g.xy*p.2,g.xy*p.1+g.yy*p.2)
def det (p q : K × K) : K := p.1*q.2-p.2*q.1
def gramDet (g : Form K) : K := g.xx*g.yy-g.xy^2

def row (g : Form K) (a b : K × K) := dual g (difference b a)
def area (r s t : K) := 2*(r*s+r*t+s*t)-(r^2+s^2+t^2)

theorem row_det (g : Form K) (a b c : K × K) :
    det (row g a b) (row g a c) = gramDet g * det (difference b a) (difference c a) := by
  simp only [det,row,dual,difference,gramDet]
  ring

theorem metric_area (g : Form K) (a b c : K × K) :
    area (distance g a b) (distance g a c) (distance g b c) =
      4*gramDet g*(det (difference b a) (difference c a))^2 := by
  simp only [area,distance,norm,difference,det,gramDet]
  ring

/-- A nonzero Heron value forces both the Gram metric and the anchor
coefficient matrix to be invertible. -/
theorem independent {g : Form K} {a b c : K × K}
    (nonzero : area (distance g a b) (distance g a c) (distance g b c)≠0) :
    det (row g a b) (row g a c)≠0 := by
  rw [metric_area] at nonzero
  rw [row_det]
  intro vanishes
  rcases mul_eq_zero.mp vanishes with bad|bad <;> simp [bad] at nonzero

def rhs (g : Form K) (a b : K × K) (r s : K) := norm g b-norm g a+r-s

/-- Cramer's rule in the Gram coordinates used by the exact orbit enumerator. -/
def reconstruct (g : Form K) (a b c : K × K) (r s t : K) : K × K :=
  let l := row g a b
  let h := row g a c
  let e := rhs g a b r s
  let f := rhs g a c r t
  let den := 2*det l h
  ((h.2*e-l.2*f)/den,(l.1*f-h.1*e)/den)

theorem linear_row (g : Form K) (p a b : K × K) :
    rhs g a b (distance g p a) (distance g p b)=
      2*((row g a b).1*p.1+(row g a b).2*p.2) := by
  simp only [rhs,row,dual,difference,distance,norm]
  ring

private theorem inverse_rows (l h p : K × K) (two : (2:K)≠0) (nz : det l h≠0) :
    ((h.2*(2*(l.1*p.1+l.2*p.2))-l.2*(2*(h.1*p.1+h.2*p.2)))/(2*det l h),
     (l.1*(2*(h.1*p.1+h.2*p.2))-h.1*(2*(l.1*p.1+l.2*p.2)))/(2*det l h))=p := by
  have den := mul_ne_zero two nz
  apply Prod.ext
  · apply (div_eq_iff den).mpr
    unfold det
    ring
  · apply (div_eq_iff den).mpr
    unfold det
    ring

theorem reconstruct_actual (two : (2:K)≠0) (g : Form K) (p a b c : K × K)
    (nonzero : det (row g a b) (row g a c)≠0) :
    reconstruct g a b c (distance g p a) (distance g p b) (distance g p c) = p := by
  simpa only [reconstruct,linear_row] using inverse_rows (row g a b) (row g a c) p two nonzero

def mapForm (f : K →+* L) (g : Form K) : Form L := ⟨f g.xx,f g.xy,f g.yy⟩
def mapPoint (f : K →+* L) (p : K × K) : L × L := (f p.1,f p.2)

theorem map_distance (f : K →+* L) (g : Form K) (p q : K × K) :
    f (distance g p q)=distance (mapForm f g) (mapPoint f p) (mapPoint f q) := by
  simp [distance,norm,difference,mapPoint,mapForm,map_ofNat]

theorem map_reconstruct (f : K →+* L) (g : Form K) (a b c : K × K) (r s t : K) :
    mapPoint f (reconstruct g a b c r s t)=
      reconstruct (mapForm f g) (mapPoint f a) (mapPoint f b) (mapPoint f c) (f r) (f s) (f t) := by
  apply Prod.ext <;> simp [reconstruct,rhs,row,dual,difference,norm,det,mapPoint,mapForm,map_ofNat]

end Erdos132.FieldTrilateration
#print axioms Erdos132.FieldTrilateration.row_det
#print axioms Erdos132.FieldTrilateration.metric_area
#print axioms Erdos132.FieldTrilateration.independent
#print axioms Erdos132.FieldTrilateration.reconstruct_actual
#print axioms Erdos132.FieldTrilateration.map_distance
#print axioms Erdos132.FieldTrilateration.map_reconstruct
