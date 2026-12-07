import PlanarGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Erdos132.SyntheticCarriers

open Erdos132.PlanarGram (Plane sqDist sqDist_coords)

structure Row where
  i : ℕ
  j : ℕ
  k : ℕ
  h : ℝ
  x : ℝ
  y : ℝ

def Row.z (r : Row) := r.h-r.x-r.y

noncomputable def Row.point (r : Row) (a b c : Plane) : Plane :=
  WithLp.toLp 2 fun l : Fin 2 => a l+(r.x/r.h)*(b l-a l)+(r.y/r.h)*(c l-a l)

def Row.formula (r : Row) (t u v a b c : ℝ) : ℝ :=
  r.h*(r.z*t+r.x*u+r.y*v) -
    (r.z*r.x*a+r.z*r.y*b+r.x*r.y*c)

theorem point_measure (r : Row) (nonzero : r.h≠0) (a b c w : Plane) (scale : ℝ) :
    r.h^2*(scale*sqDist (r.point a b c) w) =
    r.formula (scale*sqDist a w) (scale*sqDist b w) (scale*sqDist c w)
      (scale*sqDist a b) (scale*sqDist a c) (scale*sqDist b c) := by
  have coord (l : Fin 2) : (r.point a b c) l =
      a l+(r.x/r.h)*(b l-a l)+(r.y/r.h)*(c l-a l) := rfl
  simp only [Row.formula,Row.z,sqDist_coords,coord]
  field_simp [nonzero] <;> ring

noncomputable def complete (P : ℕ → Plane) (rows : ℕ → Row) (i : ℕ) : Plane :=
  if i<10 then P i else (rows i).point (P (rows i).i) (P (rows i).j) (P (rows i).k)

private theorem symm_sq (p q : Plane) : sqDist p q=sqDist q p :=
  congrArg (fun v : ℝ=>v^2) (dist_comm p q)

/-- Each additional site is placed relative to three of the ten original sites.
Verifying all its rows against the squared-distance matrix also verifies distances
between two constructed sites. -/
theorem exact_matrix (N : ℕ) (ten : 10≤N) (P : ℕ → Plane) (rows : ℕ → Row)
    (v : ℕ → ℕ → ℝ) (L : ℝ)
    (symm : ∀ i<N, ∀ j<N, v i j=v j i)
    (old : ∀ i<10, ∀ j<10, v i j=L*sqDist (P i) (P j))
    (pins : ∀ e<N, 10≤e → (rows e).i<10 ∧ (rows e).j<10 ∧
      (rows e).k<10 ∧ (rows e).h≠0)
    (eqn : ∀ e<N, 10≤e → ∀ w<N, (rows e).h^2*v e w =
      let r:=rows e
      r.formula (v r.i w) (v r.j w) (v r.k w) (v r.i r.j) (v r.i r.k) (v r.j r.k)) :
    ∀ e<N, ∀ w<N, v e w=L*sqDist (complete P rows e) (complete P rows w) := by
  have extend (w : ℕ) (hw : w<N)
      (col : ∀ i<10, v i w=L*sqDist (P i) (complete P rows w)) :
      ∀ e<N, v e w=L*sqDist (complete P rows e) (complete P rows w) := by
    intro e he
    by_cases first : e<10
    · simpa only [complete,if_pos first] using col e first
    · have tail : 10≤e := by omega
      obtain ⟨hi,hj,hk,hne⟩ := pins e he tail
      have law := eqn e he tail w hw
      change (rows e).h^2*v e w = (rows e).formula (v (rows e).i w) (v (rows e).j w)
        (v (rows e).k w) (v (rows e).i (rows e).j) (v (rows e).i (rows e).k)
        (v (rows e).j (rows e).k) at law
      rw [col _ hi,col _ hj,col _ hk,old _ hi _ hj,old _ hi _ hk,old _ hj _ hk] at law
      have tested := point_measure (rows e) hne (P (rows e).i) (P (rows e).j)
        (P (rows e).k) (complete P rows w) L
      have cancel := law.trans tested.symm
      have same := mul_left_cancel₀ (pow_ne_zero 2 hne) cancel
      simpa only [complete,if_neg first] using same
  have base (i : ℕ) (hi : i<10) : ∀ w<N,
      v w i=L*sqDist (complete P rows w) (P i) := by
    have col : ∀ j<10, v j i=L*sqDist (P j) (complete P rows i) := by
      intro j hj
      simpa only [complete,if_pos hi] using old j hj i hi
    simpa only [complete,if_pos hi] using extend i (by omega) col
  intro e he w hw
  apply extend w hw _ e he
  intro i hi
  rw [symm i (by omega) w hw,base i hi w hw,symm_sq]

#print axioms point_measure
#print axioms exact_matrix

end Erdos132.SyntheticCarriers
