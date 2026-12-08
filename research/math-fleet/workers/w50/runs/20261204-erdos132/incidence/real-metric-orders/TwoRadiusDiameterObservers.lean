import Mathlib

noncomputable section
namespace Erdos132.TwoRadiusDiameterObservers

abbrev Point := ℝ × ℝ

def leftPin : Point := (-1/2, 0)
def rightPin : Point := (1/2, 0)
def squareDist (p q : Point) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2
def normSq (p : Point) : ℝ := p.1^2 + p.2^2
def sumSq (p q : Point) : ℝ := (p.1+q.1)^2 + (p.2+q.2)^2
def turn (p : Point) : Point := (-p.1, -p.2)

def Palette (r s : ℝ) (p : Point) : Prop :=
  (squareDist p leftPin = r ∨ squareDist p leftPin = s) ∧
  (squareDist p rightPin = r ∨ squareDist p rightPin = s)

private theorem squareDist_comm (p q : Point) : squareDist p q = squareDist q p := by
  unfold squareDist
  ring

private theorem sumSq_comm (p q : Point) : sumSq p q = sumSq q p := by
  simp only [sumSq, add_comm]

private theorem sq_strict {a b : ℝ} (nonneg : 0 ≤ a) (lt : a < b) : a^2 < b^2 := by
  nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < b+a by linarith)]

private theorem sq_equal {a b : ℝ} (eq : a^2 = b^2) : a = b ∨ a = -b := by
  have prod : (a-b)*(a+b) = 0 := by nlinarith
  rcases mul_eq_zero.mp prod with h|h
  · left; linarith
  · right; linarith

theorem interior {p : Point} (nl : p ≠ leftPin) (nr : p ≠ rightPin)
    (hl : squareDist p leftPin ≤ 1) (hr : squareDist p rightPin ≤ 1) :
    -1/2 < p.1 ∧ p.1 < 1/2 := by
  dsimp [squareDist, leftPin, rightPin] at hl hr
  constructor
  · by_contra! bound
    have x : p.1 = -1/2 := by nlinarith [sq_nonneg (p.1+1/2), sq_nonneg p.2]
    have y : p.2 = 0 := by rw [x] at hr; nlinarith [sq_nonneg p.2]
    exact nl (Prod.ext x y)
  · by_contra! bound
    have x : p.1 = 1/2 := by nlinarith [sq_nonneg (p.1-1/2), sq_nonneg p.2]
    have y : p.2 = 0 := by rw [x] at hl; nlinarith [sq_nonneg p.2]
    exact nr (Prod.ext x y)

private theorem vertical {u v : ℝ}
    (side : (0 ≤ u ∧ 0 ≤ v) ∨ (u ≤ 0 ∧ v ≤ 0)) :
    (u-v)^2 ≤ u^2 ∨ (u-v)^2 ≤ v^2 := by
  rcases side with ⟨hu,hv⟩|⟨hu,hv⟩
  · rcases le_total u v with h|h
    · right; nlinarith [mul_nonneg hu (sub_nonneg.mpr h), sq_nonneg u]
    · left; nlinarith [mul_nonneg hv (sub_nonneg.mpr h), sq_nonneg v]
  · rcases le_total u v with h|h
    · left; nlinarith [mul_nonneg (neg_nonneg.mpr hv) (sub_nonneg.mpr h), sq_nonneg v]
    · right; nlinarith [mul_nonneg (neg_nonneg.mpr hu) (sub_nonneg.mpr h), sq_nonneg u]

private theorem same_half_ordered {p q : Point} (order : p.1 ≤ q.1)
    (pLeft : -1/2 < p.1) (qRight : q.1 < 1/2)
    (pr : squareDist p rightPin ≤ 1) (ql : squareDist q leftPin ≤ 1)
    (side : (0 ≤ p.2 ∧ 0 ≤ q.2) ∨ (p.2 ≤ 0 ∧ q.2 ≤ 0)) : squareDist p q < 1 := by
  dsimp [squareDist, leftPin, rightPin] at pr ql ⊢
  rcases vertical side with hp|hq
  · have strict := sq_strict (sub_nonneg.mpr order) (show q.1-p.1 < 1/2-p.1 by linarith)
    nlinarith
  · have strict := sq_strict (sub_nonneg.mpr order) (show q.1-p.1 < q.1+1/2 by linarith)
    nlinarith

/-- A diameter disjoint from the two pins has one endpoint in each open half-plane. -/
theorem opposite_ordinates {p q : Point}
    (px : -1/2 < p.1 ∧ p.1 < 1/2) (qx : -1/2 < q.1 ∧ q.1 < 1/2)
    (pl : squareDist p leftPin ≤ 1) (pr : squareDist p rightPin ≤ 1)
    (ql : squareDist q leftPin ≤ 1) (qr : squareDist q rightPin ≤ 1)
    (edge : squareDist p q = 1) : (0 < p.2 ∧ q.2 < 0) ∨ (p.2 < 0 ∧ 0 < q.2) := by
  have diff : ¬ ((0 ≤ p.2 ∧ 0 ≤ q.2) ∨ (p.2 ≤ 0 ∧ q.2 ≤ 0)) := by
    intro same
    rcases le_total p.1 q.1 with order|order
    · exact (ne_of_lt (same_half_ordered order px.1 qx.2 pr ql same)) edge
    · have swap : (0 ≤ q.2 ∧ 0 ≤ p.2) ∨ (q.2 ≤ 0 ∧ p.2 ≤ 0) := by tauto
      exact (ne_of_lt (same_half_ordered order qx.1 px.2 qr pl swap))
        ((squareDist_comm q p).trans edge)
  by_cases hp : 0 < p.2
  · left
    exact ⟨hp,lt_of_not_ge (fun hq => diff (Or.inl ⟨hp.le,hq⟩))⟩
  · have hq : 0 < q.2 := lt_of_not_ge (fun neg => diff (Or.inr ⟨le_of_not_gt hp,neg⟩))
    exact Or.inr ⟨lt_of_not_ge (fun pos => diff (Or.inl ⟨pos,hq.le⟩)),hq⟩

theorem palette_turn {r s : ℝ} {p : Point} (hp : Palette r s p) : Palette r s (turn p) := by
  have l : squareDist (turn p) leftPin = squareDist p rightPin := by
    dsimp [squareDist,turn,leftPin,rightPin]
    ring
  have h : squareDist (turn p) rightPin = squareDist p leftPin := by
    dsimp [squareDist,turn,leftPin,rightPin]
    ring
  exact ⟨l.symm ▸ hp.2,h.symm ▸ hp.1⟩

private theorem off_axis {r s : ℝ} {p : Point} (hp : Palette r s p) (nx : p.1 ≠ 0) :
    p.1^2 = (r-s)^2/4 ∧ normSq p = (r+s)/2-1/4 := by
  rcases hp with ⟨hl,hr⟩
  dsimp [squareDist,leftPin,rightPin] at hl hr
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · exact (nx (by nlinarith)).elim
  · have eq : r-s = 2*p.1 := by nlinarith
    exact ⟨by rw [eq]; ring,by unfold normSq; nlinarith⟩
  · have eq : r-s = -(2*p.1) := by nlinarith
    exact ⟨by rw [eq]; ring,by unfold normSq; nlinarith⟩
  · exact (nx (by nlinarith)).elim


#print axioms interior
#print axioms opposite_ordinates
#print axioms palette_turn

end Erdos132.TwoRadiusDiameterObservers
