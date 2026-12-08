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
  unfold sumSq
  ring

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
    have yy : p.2^2 = 0 := by rw [x] at hr; nlinarith [sq_nonneg p.2]
    have y : p.2 = 0 := by simpa using yy
    exact nl (Prod.ext x y)
  · by_contra! bound
    have x : p.1 = 1/2 := by nlinarith [sq_nonneg (p.1-1/2), sq_nonneg p.2]
    have yy : p.2^2 = 0 := by rw [x] at hl; nlinarith [sq_nonneg p.2]
    have y : p.2 = 0 := by simpa using yy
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
  constructor
  · rw [l]; exact hp.2
  · rw [h]; exact hp.1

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


private noncomputable def column (p : Point) : Fin 3 :=
  if p.1 < 0 then 0 else if p.1 = 0 then 1 else 2

private theorem column_axis (p : Point) : column p = 1 ↔ p.1 = 0 := by
  by_cases hn : p.1 < 0
  · simp [column, hn, ne_of_lt hn]
  · by_cases hz : p.1 = 0 <;> simp [column, hn, hz]

private theorem column_negative (p : Point) : column p = 0 ↔ p.1 < 0 := by
  by_cases hn : p.1 < 0
  · simp [column, hn]
  · by_cases hz : p.1 = 0 <;> simp [column, hn, hz]

private theorem off_column_unique {r s : ℝ} {p q : Point}
    (hp : Palette r s p) (hq : Palette r s q) (py : 0 < p.2) (qy : 0 < q.2)
    (px : p.1 ≠ 0) (qx : q.1 ≠ 0) (same : column p = column q) : p = q := by
  obtain ⟨xp,np⟩ := off_axis hp px
  obtain ⟨xq,nq⟩ := off_axis hq qx
  have x : p.1 = q.1 := by
    rcases sq_equal (xp.trans xq.symm) with h|h
    · exact h
    · by_cases hn : p.1 < 0
      · have neg := (column_negative q).mp (same.symm.trans ((column_negative p).mpr hn))
        linarith
      · have qn : ¬ q.1 < 0 := fun neg =>
          hn ((column_negative p).mp (same.trans ((column_negative q).mpr neg)))
        have pnonneg := le_of_not_gt hn
        have qnonneg := le_of_not_gt qn
        exact (px (by linarith)).elim
  unfold normSq at np nq
  rw [x] at np
  have yy : p.2^2 = q.2^2 := by linarith
  rcases sq_equal yy with y|y
  · exact Prod.ext x y
  · linarith

private theorem axis_increase {p q z : Point}
    (px : p.1 = 0) (qx : q.1 = 0) (py : 0 < p.2) (zy : 0 < z.2) (order : p.2 < q.2) :
    sumSq p z < sumSq q z := by
  have rise := sq_strict (show 0 ≤ p.2 + z.2 by linarith)
    (show p.2 + z.2 < q.2 + z.2 by linarith)
  unfold sumSq
  rw [px,qx]
  linarith

private theorem column_injective {r s : ℝ} {u v : Fin 3 → Point}
    (ui : Function.Injective u) (uy : ∀ i, 0 < (u i).2) (vy : ∀ i, 0 < (v i).2)
    (pu : ∀ i, Palette r s (u i)) (edge : ∀ i, sumSq (u i) (v i) = 1)
    (cap : ∀ i j, sumSq (u i) (v j) ≤ 1) : Function.Injective (fun i => column (u i)) := by
  intro i j same
  apply ui
  by_cases ix : (u i).1 = 0
  · have jx := (column_axis (u j)).mp (same.symm.trans ((column_axis (u i)).mpr ix))
    apply Prod.ext (ix.trans jx.symm)
    rcases lt_trichotomy (u i).2 (u j).2 with h|h|h
    · have rise := axis_increase ix jx (uy i) (vy i) h
      linarith [edge i,cap j i]
    · exact h
    · have rise := axis_increase jx ix (uy j) (vy j) h
      linarith [edge j,cap i j]
  · have jx : (u j).1 ≠ 0 := fun h =>
      ix ((column_axis (u i)).mp (same.trans ((column_axis (u j)).mpr h)))
    exact off_column_unique (pu i) (pu j) (uy i) (uy j) ix jx same

private theorem spare : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

private theorem axis_high {p c : Point}
    (px : p.1 = 0) (py : 0 < p.2) (cx : c.1 ≠ 0)
    (n : normSq c = 1/4) (d : sumSq p c = 1) : 1/2 < p.2 := by
  unfold normSq at n
  unfold sumSq at d
  rw [px] at d
  have pos : 0 < c.1^2 := by positivity
  have high : 1/4 < p.2^2 := by nlinarith [sq_nonneg (p.2-c.2)]
  by_contra! small
  nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 1/2 + p.2 by linarith)]

private theorem axis_radius {r s : ℝ} {p : Point} (hp : Palette r s p) (px : p.1 = 0) :
    p.2^2 + 1/4 = r ∨ p.2^2 + 1/4 = s := by
  have h : squareDist p leftPin = p.2^2 + 1/4 := by
    dsimp [squareDist,leftPin]
    rw [px]
    ring
  rw [← h]
  exact hp.1

private theorem axis_collapse {r s t u : ℝ} (rs : r+s = 1) (height : t+u = 1)
    (ht : t^2+1/4 = r ∨ t^2+1/4 = s) (hu : u^2+1/4 = r ∨ u^2+1/4 = s) : r = s := by
  have relation : t^2 = u^2 ∨ t^2+u^2 = 1/2 := by
    rcases ht with h|h <;> rcases hu with k|k <;> first | (left; linarith) | (right; linarith)
  have equal : t = u := by
    rcases relation with same|sum
    · rcases sq_equal same with h|h
      · exact h
      · linarith
    · have hs : (t+u)^2 = 1 := by rw [height]; norm_num
      have zz : (t-u)^2 = 0 := by nlinarith
      have z : t-u = 0 := by simpa using zz
      linarith
  have half : t = 1/2 := by linarith
  rcases ht with ht|ht <;> rw [half] at ht <;> linarith


#print axioms interior
#print axioms opposite_ordinates
#print axioms palette_turn

end Erdos132.TwoRadiusDiameterObservers
