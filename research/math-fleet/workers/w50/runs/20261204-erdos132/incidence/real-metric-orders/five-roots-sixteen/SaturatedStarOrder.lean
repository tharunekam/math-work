import TwoRadiusDiameterObservers
import Mathlib

noncomputable section
namespace Erdos132.SaturatedDiameterStar
open Erdos132.TwoRadiusDiameterObservers

def leftRange (p : Point) := squareDist p leftPin
def rightRange (p : Point) := squareDist p rightPin
def mirror (p : Point) : Point := (-p.1, p.2)

private theorem sq_lt {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : a^2 < b^2 := by
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < b+a by linarith)]

private theorem sq_le {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a^2 ≤ b^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b+a by linarith)]

theorem turn_square (p q : Point) : squareDist (turn p) (turn q) = squareDist p q := by
  dsimp [squareDist,turn]
  ring
theorem mirror_square (p q : Point) : squareDist (mirror p) (mirror q) = squareDist p q := by
  dsimp [squareDist,mirror]
  ring
theorem square_comm (p q : Point) : squareDist p q = squareDist q p := by
  dsimp [squareDist]
  ring
theorem turn_left (p : Point) : leftRange (turn p) = rightRange p := by
  dsimp [leftRange,rightRange,squareDist,turn,leftPin,rightPin]
  ring
theorem turn_right (p : Point) : rightRange (turn p) = leftRange p := by
  dsimp [leftRange,rightRange,squareDist,turn,leftPin,rightPin]
  ring
theorem mirror_left (p : Point) : leftRange (mirror p) = rightRange p := by
  dsimp [leftRange,rightRange,squareDist,mirror,leftPin,rightPin]
  ring

/-- Upper endpoints with opposing diameter mates. The final condition says
that the indicated upper endpoint maximizes distance to its own lower mate. -/
structure Facing {k : ℕ} (u m : Fin k → Point) : Prop where
  lens : ∀ i, -1/2 < (u i).1 ∧ (u i).1 < 1/2
  mates : ∀ i, -1/2 < (m i).1 ∧ (m i).1 < 1/2
  up : ∀ i, 0 < (u i).2
  down : ∀ i, (m i).2 < 0
  inj : Function.Injective u
  far : ∀ i j, squareDist (u i) (m j) ≤ squareDist (u j) (m j)

private theorem left_order {p q w : Point} (px : -1/2 < p.1) (ord : p.1 < q.1)
    (py : 0 < p.2) (qy : 0 < q.2) (wx : -1/2 < w.1) (wy : w.2 < 0)
    (cap : squareDist p w ≤ squareDist q w) : leftRange p < leftRange q := by
  by_contra! bad
  dsimp [leftRange,squareDist,leftPin] at bad
  have h := sq_lt (by linarith : 0 ≤ p.1-(-1/2))
    (by linarith : p.1-(-1/2) < q.1-(-1/2))
  have yy : q.2 < p.2 := by
    by_contra! y
    nlinarith [sq_le py.le y]
  dsimp [squareDist] at cap
  nlinarith [mul_pos (sub_pos.mpr ord) (show 0<w.1+1/2 by linarith),
    mul_pos (sub_pos.mpr yy) (neg_pos.mpr wy)]

private theorem y_le {p q w : Point} (xx : p.1=q.1) (qy : 0<q.2) (wy : w.2<0)
    (cap : squareDist p w ≤ squareDist q w) : p.2 ≤ q.2 := by
  by_contra! bad
  dsimp [squareDist] at cap
  rw [xx] at cap
  nlinarith [sq_lt (by linarith : 0≤q.2-w.2) (by linarith : q.2-w.2<p.2-w.2)]

theorem Facing.x_inj {k} {u m : Fin k → Point} (h : Facing u m) :
    Function.Injective (fun i => (u i).1) := by
  intro i j eq
  apply h.inj
  exact Prod.ext eq (le_antisymm (y_le eq (h.up j) (h.down j) (h.far i j))
    (y_le eq.symm (h.up i) (h.down i) (h.far j i)))

private theorem Facing.forward {k} {u m : Fin k → Point} (h : Facing u m) {i j}
    (ord : (u i).1 < (u j).1) : leftRange (u i) < leftRange (u j) :=
  left_order (h.lens i).1 ord (h.up i) (h.up j) (h.mates j).1 (h.down j) (h.far i j)

theorem Facing.left_lt {k} {u m : Fin k → Point} (h : Facing u m) (i j) :
    leftRange (u i) < leftRange (u j) ↔ (u i).1 < (u j).1 := by
  refine ⟨fun a => ?_,h.forward⟩
  rcases lt_trichotomy ((u i).1) ((u j).1) with yes | eq | bad
  · exact yes
  · obtain rfl := h.x_inj eq
    exact (lt_irrefl _ a).elim
  · exact (lt_asymm a (h.forward bad)).elim

theorem Facing.mirrored {k} {u m : Fin k → Point} (h : Facing u m) :
    Facing (fun i => mirror (u i)) (fun i => mirror (m i)) := by
  refine ⟨?_,?_,h.up,h.down,?_,?_⟩
  · intro i
    change -1/2 < -(u i).1 ∧ -(u i).1 < 1/2
    constructor <;> linarith [(h.lens i).1,(h.lens i).2]
  · intro i
    change -1/2 < -(m i).1 ∧ -(m i).1 < 1/2
    constructor <;> linarith [(h.mates i).1,(h.mates i).2]
  · intro i j eq
    apply h.inj
    have ex := congrArg Prod.fst eq
    have ey := congrArg Prod.snd eq
    exact Prod.ext (neg_inj.mp ex) ey
  · intro i j
    simpa only [mirror_square] using h.far i j

theorem Facing.opposite_orders {k} {u m : Fin k → Point} (h : Facing u m) (i j) :
    leftRange (u i) < leftRange (u j) ↔ rightRange (u j) < rightRange (u i) := by
  have r := h.mirrored.left_lt j i
  simp only [mirror_left] at r
  change rightRange (u j) < rightRange (u i) ↔ -(u j).1 < -(u i).1 at r
  rw [neg_lt_neg_iff] at r
  exact (h.left_lt i j).trans r.symm

theorem Facing.left_inj {k} {u m : Fin k → Point} (h : Facing u m) :
    Function.Injective (fun i => leftRange (u i)) := by
  intro i j eq
  rcases lt_trichotomy ((u i).1) ((u j).1) with e|e|e
  · exact ((h.forward e).ne eq).elim
  · exact h.x_inj e
  · exact ((h.forward e).ne eq.symm).elim

theorem Facing.right_inj {k} {u m : Fin k → Point} (h : Facing u m) :
    Function.Injective (fun i => rightRange (u i)) := by
  simpa only [mirror_left] using h.mirrored.left_inj

end Erdos132.SaturatedDiameterStar

#print axioms Erdos132.SaturatedDiameterStar.Facing.opposite_orders
