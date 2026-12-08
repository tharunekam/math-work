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

private theorem column_injective {ι : Type*} {r s : ℝ} {u v : ι → Point}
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


/-- Two triples in the upper half-plane, with the lower triple reflected through the origin.
    Three distinct matched cross-distances cannot all be diameter distances. -/
theorem no_three_oriented {r s : ℝ} {u v : Fin 3 → Point}
    (ui : Function.Injective u) (vi : Function.Injective v)
    (uy : ∀ i, 0 < (u i).2) (vy : ∀ i, 0 < (v i).2)
    (pu : ∀ i, Palette r s (u i)) (pv : ∀ i, Palette r s (v i))
    (edge : ∀ i, sumSq (u i) (v i) = 1) (cap : ∀ i j, sumSq (u i) (v j) ≤ 1) : False := by
  have uc := column_injective ui uy vy pu edge cap
  have vc := column_injective vi vy uy pv
    (fun i => (sumSq_comm _ _).trans (edge i))
    (fun i j => (sumSq_comm _ _).le.trans (cap j i))
  have ucovers : Function.Surjective (fun i => column (u i)) := Finite.surjective_of_injective uc
  have vcovers : Function.Surjective (fun i => column (v i)) := Finite.surjective_of_injective vc
  obtain ⟨a,ha⟩ := ucovers 0
  obtain ⟨b,hb⟩ := vcovers 0
  have ax := ne_of_lt ((column_negative (u a)).mp ha)
  have bx := ne_of_lt ((column_negative (v b)).mp hb)
  have common := off_column_unique (pu a) (pv b) (uy a) (vy b) ax bx (ha.trans hb.symm)
  have upper : 4*((r+s)/2-1/4) ≤ 1 := by
    have d := cap a b
    rw [← common] at d
    have n := (off_axis (pu a) ax).2
    unfold normSq at n
    unfold sumSq at d
    nlinarith
  obtain ⟨i,hi⟩ := ucovers 1
  obtain ⟨j,hj⟩ := vcovers 1
  have ix := (column_axis (u i)).mp hi
  have jx := (column_axis (v j)).mp hj
  have uoff : ∀ k, k ≠ i → (u k).1 ≠ 0 := fun k ne hz =>
    ne (uc (((column_axis (u k)).mpr hz).trans hi.symm))
  have voff : ∀ k, k ≠ j → (v k).1 ≠ 0 := fun k ne hz =>
    ne (vc (((column_axis (v k)).mpr hz).trans hj.symm))
  obtain ⟨k,ki,kj⟩ := spare i j
  have lower : 1 ≤ 4*((r+s)/2-1/4) := by
    have p := (off_axis (pu k) (uoff k ki)).2
    have q := (off_axis (pv k) (voff k kj)).2
    have d := edge k
    unfold normSq at p q
    unfold sumSq at d
    nlinarith [sq_nonneg ((u k).1-(v k).1),sq_nonneg ((u k).2-(v k).2)]
  have radius : (r+s)/2-1/4 = 1/4 := by linarith
  have rs : r+s = 1 := by linarith
  have ij : i = j := by
    by_contra ne
    have viNorm := ((off_axis (pv i) (voff i ne)).2).trans radius
    have ujNorm := ((off_axis (pu j) (uoff j (Ne.symm ne))).2).trans radius
    have high := axis_high ix (uy i) (voff i ne) viNorm (edge i)
    have high' := axis_high jx (vy j) (uoff j (Ne.symm ne)) ujNorm
      ((sumSq_comm _ _).trans (edge j))
    have far := sq_strict (show (0:ℝ) ≤ 1 by norm_num)
      (show (1:ℝ) < (u i).2 + (v j).2 by linarith)
    have d := cap i j
    unfold sumSq at d
    rw [ix,jx] at d
    nlinarith
  subst j
  have d := edge i
  unfold sumSq at d
  rw [ix,jx] at d
  have heights : ((u i).2+(v i).2)^2 = (1:ℝ)^2 := by nlinarith
  have height : (u i).2+(v i).2 = 1 := by
    rcases sq_equal heights with h|h
    · exact h
    · linarith [uy i,vy i]
  have equal := axis_collapse rs height (axis_radius (pu i) ix) (axis_radius (pv i) jx)
  have zero := (off_axis (pu a) ax).1
  rw [equal] at zero
  apply ax
  simpa using zero


private theorem turn_injective : Function.Injective turn := by
  intro p q h
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  dsimp [turn] at x y
  exact Prod.ext (by linarith) (by linarith)

private theorem sumSq_turn (p q : Point) : sumSq p (turn q) = squareDist p q := by
  dsimp [sumSq,turn,squareDist] <;> ring

/-- The six endpoints are encoded by an embedding, so the three edges are pairwise disjoint. -/
theorem no_three_coordinate (S : Finset Point) (Pmem : leftPin ∈ S) (Qmem : rightPin ∈ S)
    (diam : ∀ p ∈ S, ∀ q ∈ S, squareDist p q ≤ 1) (r s : ℝ)
    (a : (Fin 3 × Bool) ↪ Point) (inside : ∀ k, a k ∈ S)
    (pins : ∀ k, a k ≠ leftPin ∧ a k ≠ rightPin)
    (pal : ∀ k, Palette r s (a k))
    (edge : ∀ i, squareDist (a (i,false)) (a (i,true)) = 1) : False := by
  have L (k) := diam (a k) (inside k) leftPin Pmem
  have R (k) := diam (a k) (inside k) rightPin Qmem
  have x (k) := interior (pins k).1 (pins k).2 (L k) (R k)
  have orient : ∀ i, ∃ b : Bool, 0 < (a (i,b)).2 ∧ (a (i,!b)).2 < 0 := by
    intro i
    rcases opposite_ordinates (x (i,false)) (x (i,true))
      (L (i,false)) (R (i,false)) (L (i,true)) (R (i,true)) (edge i) with h|h
    · exact ⟨false,h.1,h.2⟩
    · exact ⟨true,h.2,h.1⟩
  choose b upper lower using orient
  let u : Fin 3 → Point := fun i => a (i,b i)
  let v : Fin 3 → Point := fun i => turn (a (i,!(b i)))
  apply no_three_oriented (u := u) (v := v) (r := r) (s := s)
  · intro i j h
    exact congrArg Prod.fst (a.injective h)
  · intro i j h
    exact congrArg Prod.fst (a.injective (turn_injective h))
  · exact upper
  · intro i
    exact neg_pos.mpr (lower i)
  · exact fun i => pal (i,b i)
  · exact fun i => palette_turn (pal (i,!(b i)))
  · intro i
    change sumSq (a (i,b i)) (turn (a (i,!(b i)))) = 1
    rw [sumSq_turn]
    cases h : b i with
    | false => exact edge i
    | true => exact (squareDist_comm _ _).trans (edge i)
  · intro i j
    change sumSq (a (i,b i)) (turn (a (j,!(b j)))) ≤ 1
    rw [sumSq_turn]
    exact diam _ (inside _) _ (inside _)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def xy (p : Plane) : Point := (p 0,p 1)

private theorem squareDist_xy (p q : Plane) : squareDist (xy p) (xy q) = dist p q ^ 2 := by
  simp [squareDist,xy,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]

private theorem squared_options {x r s : ℝ} (h : x = r ∨ x = s) :
    x^2 = r^2 ∨ x^2 = s^2 := h.imp (congrArg (fun z : ℝ => z^2)) (congrArg (fun z : ℝ => z^2))


private theorem transport_euclidean (S : Finset Plane) (P Q : Plane) (f : Plane → Point)
    (point_dist : ∀ x y, squareDist (f x) (f y) = dist x y ^ 2)
    (fp : f P = leftPin) (fq : f Q = rightPin)
    (Pmem : P ∈ S) (Qmem : Q ∈ S) (diam : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ 1)
    (r s : ℝ) (a : (Fin 3 × Bool) ↪ Plane) (inside : ∀ k, a k ∈ S)
    (pins : ∀ k, a k ≠ P ∧ a k ≠ Q)
    (pal : ∀ k, (dist (a k) P = r ∨ dist (a k) P = s) ∧
      (dist (a k) Q = r ∨ dist (a k) Q = s))
    (edge : ∀ i, dist (a (i,false)) (a (i,true)) = 1) : False := by
  classical
  have inj : Function.Injective f := by
    intro x y eq
    have d := (point_dist x y).symm
    rw [eq] at d
    have h : dist x y ^ 2 = 0 := by simpa [squareDist] using d
    exact dist_eq_zero.mp (by simpa using h)
  let T := S.image f
  let A : (Fin 3 × Bool) ↪ Point := a.trans ⟨f,inj⟩
  have mem {p : Plane} (hp : p ∈ S) : f p ∈ T := Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have bounded : ∀ p ∈ T, ∀ q ∈ T, squareDist p q ≤ 1 := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    rw [point_dist]
    have d := diam x hx y hy
    nlinarith [mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ 1+dist x y by positivity)]
  apply no_three_coordinate T (r := r^2) (s := s^2) (a := A)
  · rw [← fp]; exact mem Pmem
  · rw [← fq]; exact mem Qmem
  · exact bounded
  · exact fun k => mem (inside k)
  · intro k
    exact ⟨fun h => (pins k).1 (inj (h.trans fp.symm)),
      fun h => (pins k).2 (inj (h.trans fq.symm))⟩
  · intro k
    change Palette (r^2) (s^2) (f (a k))
    unfold Palette
    simp only [← fp,← fq,point_dist]
    exact ⟨squared_options (pal k).1,squared_options (pal k).2⟩
  · intro i
    change squareDist (f (a (i,false))) (f (a (i,true))) = 1
    rw [point_dist,edge i] <;> norm_num

/-- The fixed-coordinate form of the Euclidean observer obstruction. -/
theorem no_three_two_radius_diameters (S : Finset Plane) (P Q : Plane)
    (Px : P 0 = -1/2) (Py : P 1 = 0) (Qx : Q 0 = 1/2) (Qy : Q 1 = 0)
    (Pmem : P ∈ S) (Qmem : Q ∈ S) (diam : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ 1)
    (r s : ℝ) (a : (Fin 3 × Bool) ↪ Plane) (inside : ∀ k, a k ∈ S)
    (pins : ∀ k, a k ≠ P ∧ a k ≠ Q)
    (pal : ∀ k, (dist (a k) P = r ∨ dist (a k) P = s) ∧
      (dist (a k) Q = r ∨ dist (a k) Q = s))
    (edge : ∀ i, dist (a (i,false)) (a (i,true)) = 1) : False :=
  transport_euclidean S P Q xy squareDist_xy (Prod.ext Px Py) (Prod.ext Qx Qy)
    Pmem Qmem diam r s a inside pins pal edge

private def normalize (p q x : Point) : Point :=
  ((x.1-p.1)*(q.1-p.1) + (x.2-p.2)*(q.2-p.2) - 1/2,
   (q.1-p.1)*(x.2-p.2) - (q.2-p.2)*(x.1-p.1))

private theorem normalize_square (p q x y : Point) :
    squareDist (normalize p q x) (normalize p q y) = squareDist p q * squareDist x y := by
  dsimp [squareDist,normalize] <;> ring

private theorem normalize_left (p q : Point) : normalize p q p = leftPin := by
  apply Prod.ext <;> dsimp [normalize,leftPin] <;> ring

private theorem normalize_right {p q : Point} (d : squareDist p q = 1) :
    normalize p q q = rightPin := by
  unfold squareDist at d
  apply Prod.ext <;> dsimp [normalize,rightPin] <;> nlinarith

/-- For any two unit-distance pins in any Euclidean finset of diameter at most one, observers
    whose distances to both pins lie in a common pair of radii cannot cover three disjoint
    unit edges. The coordinates of every site and both pins are unrestricted. -/
theorem no_three_at_unit_pins (S : Finset Plane) (P Q : Plane)
    (Pmem : P ∈ S) (Qmem : Q ∈ S) (unit : dist P Q = 1)
    (diam : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ 1) (r s : ℝ) (a : (Fin 3 × Bool) ↪ Plane)
    (inside : ∀ k, a k ∈ S) (pins : ∀ k, a k ≠ P ∧ a k ≠ Q)
    (pal : ∀ k, (dist (a k) P = r ∨ dist (a k) P = s) ∧
      (dist (a k) Q = r ∨ dist (a k) Q = s))
    (edge : ∀ i, dist (a (i,false)) (a (i,true)) = 1) : False := by
  have unitSq : squareDist (xy P) (xy Q) = 1 := by rw [squareDist_xy,unit] <;> norm_num
  let f := fun x : Plane => normalize (xy P) (xy Q) (xy x)
  have preserved (x y : Plane) : squareDist (f x) (f y) = dist x y ^ 2 := by
    change squareDist (normalize (xy P) (xy Q) (xy x)) (normalize (xy P) (xy Q) (xy y)) = _
    rw [normalize_square,unitSq,one_mul,squareDist_xy]
  exact transport_euclidean S P Q f preserved (normalize_left _ _) (normalize_right unitSq)
    Pmem Qmem diam r s a inside pins pal edge



/-- A diametral pair of any positive length has at most two pairwise disjoint further
    diameter edges among its common two-radius observers. -/
theorem no_three_at_diameter_pins (S : Finset Plane) (P Q : Plane)
    (Pmem : P ∈ S) (Qmem : Q ∈ S) (distinct : P ≠ Q)
    (diam : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ dist P Q) (r s : ℝ)
    (a : (Fin 3 × Bool) ↪ Plane) (inside : ∀ k, a k ∈ S)
    (pins : ∀ k, a k ≠ P ∧ a k ≠ Q)
    (pal : ∀ k, (dist (a k) P = r ∨ dist (a k) P = s) ∧
      (dist (a k) Q = r ∨ dist (a k) Q = s))
    (edge : ∀ i, dist (a (i,false)) (a (i,true)) = dist P Q) : False := by
  classical
  let d := dist P Q
  have hd : 0 < d := dist_pos.mpr distinct
  let f := fun x : Plane => d⁻¹ • x
  have measure (x y : Plane) : dist (f x) (f y) = dist x y / d := by
    change dist (d⁻¹ • x) (d⁻¹ • y) = _
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),div_eq_mul_inv] <;> ring
  have inj : Function.Injective f := by
    intro x y eq
    have h : dist x y / d = 0 := by rw [← measure,eq,dist_self]
    have hh := (div_eq_iff hd.ne').mp h
    exact dist_eq_zero.mp (by simpa using hh)
  let T := S.image f
  let A : (Fin 3 × Bool) ↪ Plane := a.trans ⟨f,inj⟩
  have mem {x : Plane} (hx : x ∈ S) : f x ∈ T := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have unit : dist (f P) (f Q) = 1 := (measure P Q).trans (div_self hd.ne')
  have choices {x : ℝ} (h : x = r ∨ x = s) : x/d = r/d ∨ x/d = s/d :=
    h.imp (congrArg (fun z : ℝ => z/d)) (congrArg (fun z : ℝ => z/d))
  refine no_three_at_unit_pins T (f P) (f Q) (mem Pmem) (mem Qmem) unit ?_
    (r/d) (s/d) A (fun k => mem (inside k)) ?_ ?_ ?_
  · intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    rw [measure]
    exact (div_le_one hd).mpr (diam x hx y hy)
  · exact fun k => ⟨fun h => (pins k).1 (inj h),fun h => (pins k).2 (inj h)⟩
  · intro k
    change (dist (f (a k)) (f P) = _ ∨ dist (f (a k)) (f P) = _) ∧
      (dist (f (a k)) (f Q) = _ ∨ dist (f (a k)) (f Q) = _)
    simp only [measure]
    exact ⟨choices (pal k).1,choices (pal k).2⟩
  · intro i
    change dist (f (a (i,false))) (f (a (i,true))) = 1
    rw [measure,edge i]
    exact div_self hd.ne'


/-- Equal opposite cross-distances make the midpoint displacement orthogonal to each of
    the two directions. Independent directions force the midpoint displacement to vanish. -/
theorem common_midpoint_coordinates (m n v w : Point)
    (independent : v.1*w.2-v.2*w.1 ≠ 0)
    (same : squareDist (m+v) (n+w) = squareDist (m-v) (n-w))
    (other : squareDist (m+v) (n-w) = squareDist (m-v) (n+w)) : m = n := by
  change ((m.1+v.1)-(n.1+w.1))^2 + ((m.2+v.2)-(n.2+w.2))^2 =
    ((m.1-v.1)-(n.1-w.1))^2 + ((m.2-v.2)-(n.2-w.2))^2 at same
  change ((m.1+v.1)-(n.1-w.1))^2 + ((m.2+v.2)-(n.2-w.2))^2 =
    ((m.1-v.1)-(n.1+w.1))^2 + ((m.2-v.2)-(n.2+w.2))^2 at other
  have dv : (m.1-n.1)*v.1 + (m.2-n.2)*v.2 = 0 := by nlinarith only [same,other]
  have dw : (m.1-n.1)*w.1 + (m.2-n.2)*w.2 = 0 := by nlinarith only [same,other]
  have dx : (m.1-n.1)*(v.1*w.2-v.2*w.1) = 0 := calc
    _ = ((m.1-n.1)*v.1 + (m.2-n.2)*v.2)*w.2 -
        ((m.1-n.1)*w.1 + (m.2-n.2)*w.2)*v.2 := by ring
    _ = 0 := by rw [dv,dw] <;> ring
  have dy : (m.2-n.2)*(v.1*w.2-v.2*w.1) = 0 := calc
    _ = ((m.1-n.1)*w.1 + (m.2-n.2)*w.2)*v.1 -
        ((m.1-n.1)*v.1 + (m.2-n.2)*v.2)*w.1 := by ring
    _ = 0 := by rw [dv,dw] <;> ring
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp dx).resolve_right independent))
    (sub_eq_zero.mp ((mul_eq_zero.mp dy).resolve_right independent))

/-- The two nonparallel segments have a common midpoint if both opposite pairs of cross
    distances agree. The lengths of the two segments are arbitrary. -/
theorem common_midpoint_of_opposite_cross_distances (m n v w : Plane)
    (independent : v 0*w 1-v 1*w 0 ≠ 0)
    (same : dist (m+v) (n+w) = dist (m-v) (n-w))
    (other : dist (m+v) (n-w) = dist (m-v) (n+w)) : m = n := by
  have a := congrArg (fun t : ℝ => t^2) same
  have b := congrArg (fun t : ℝ => t^2) other
  change dist (m+v) (n+w) ^ 2 = dist (m-v) (n-w) ^ 2 at a
  change dist (m+v) (n-w) ^ 2 = dist (m-v) (n+w) ^ 2 at b
  rw [← squareDist_xy,← squareDist_xy] at a b
  have eq : xy m = xy n := common_midpoint_coordinates (xy m) (xy n) (xy v) (xy w)
    independent a b
  ext i
  fin_cases i
  · exact congrArg Prod.fst eq
  · exact congrArg Prod.snd eq


private theorem zero_squareDist {p q : Point} (h : squareDist p q = 0) : p = q := by
  unfold squareDist at h
  have xx : (p.1-q.1)^2 = 0 := by nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
  have yy : (p.2-q.2)^2 = 0 := by nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
  exact Prod.ext (sub_eq_zero.mp (by simpa using xx)) (sub_eq_zero.mp (by simpa using yy))

private theorem parallel_equal_norm {v w : Point} (equal : normSq v = normSq w)
    (parallel : v.1*w.2-v.2*w.1 = 0) : w = v ∨ w = -v := by
  have factor : squareDist w v * squareDist w (-v) =
      (normSq v-normSq w)^2 + 4*(v.1*w.2-v.2*w.1)^2 := by
    dsimp [squareDist,normSq] <;> ring
  rw [equal,parallel] at factor
  have zero : squareDist w v * squareDist w (-v) = 0 := by simpa using factor
  exact (mul_eq_zero.mp zero).imp zero_squareDist zero_squareDist

private theorem opposite_caps {m n v : Point}
    (cap : squareDist (m+v) (n-v) ≤ 4*normSq v)
    (cap' : squareDist (m-v) (n+v) ≤ 4*normSq v) : m = n := by
  change ((m.1+v.1)-(n.1-v.1))^2 + ((m.2+v.2)-(n.2-v.2))^2 ≤
    4*(v.1^2+v.2^2) at cap
  change ((m.1-v.1)-(n.1+v.1))^2 + ((m.2-v.2)-(n.2+v.2))^2 ≤
    4*(v.1^2+v.2^2) at cap'
  apply zero_squareDist
  unfold squareDist
  nlinarith [sq_nonneg (m.1-n.1),sq_nonneg (m.2-n.2)]

/-- For genuine diameters, parallel directions are handled by the cross-distance bounds.
    The two inequalities for the other endpoints follow from the opposite equalities. -/
theorem common_midpoint_of_diametral_cross_distances (m n v w : Point)
    (equal : normSq v = normSq w)
    (same : squareDist (m+v) (n+w) = squareDist (m-v) (n-w))
    (other : squareDist (m+v) (n-w) = squareDist (m-v) (n+w))
    (cap : squareDist (m+v) (n+w) ≤ 4*normSq v)
    (cap' : squareDist (m+v) (n-w) ≤ 4*normSq v) : m = n := by
  by_cases h : v.1*w.2-v.2*w.1 = 0
  · rcases parallel_equal_norm equal h with eq|eq
    · subst w
      exact opposite_caps cap' (other.ge.trans cap')
    · rw [eq,add_neg_eq_sub,sub_neg_eq_add] at same
      rw [eq,add_neg_eq_sub] at cap
      exact opposite_caps cap (same.ge.trans cap)
  · exact common_midpoint_coordinates m n v w h same other


private theorem off_point_heights {r s : ℝ} {p q : Point}
    (pp : Palette r s p) (pq : Palette r s q) (px : p.1 ≠ 0) (qx : q.1 ≠ 0)
    (py : 0 < p.2) (qy : 0 < q.2) :
    (p.1 = q.1 ∨ p.1 = -q.1) ∧ p.2 = q.2 := by
  obtain ⟨xp,np⟩ := off_axis pp px
  obtain ⟨xq,nq⟩ := off_axis pq qx
  have sameX := xp.trans xq.symm
  unfold normSq at np nq
  have sameY : p.2^2 = q.2^2 := by linarith
  refine ⟨sq_equal sameX,?_⟩
  rcases sq_equal sameY with h|h
  · exact h
  · linarith

private theorem axis_difference {r s : ℝ} {p q : Point}
    (pp : Palette r s p) (pq : Palette r s q) (px : p.1 = 0) (qx : q.1 ≠ 0) :
    (p.2^2 - normSq q)^2 = q.1^2 := by
  obtain ⟨x,n⟩ := off_axis pq qx
  rcases axis_radius pp px with h|h
  · have eq : p.2^2 - normSq q = (r-s)/2 := by linarith
    rw [eq,x] <;> ring
  · have eq : p.2^2 - normSq q = -(r-s)/2 := by linarith
    rw [eq,x] <;> ring

private theorem sq_bound {u v : ℝ} (v0 : 0 ≤ v) (h : u^2 ≤ v^2) : u ≤ v := by
  by_contra! lt
  exact (not_lt_of_ge h) (sq_strict v0 lt)

private theorem sq_monotone {u v : ℝ} (u0 : 0 ≤ u) (h : u ≤ v) : u^2 ≤ v^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ v+u by linarith)]

private theorem axis_no_circular_edge {r s : ℝ} {p q : Point}
    (pp : Palette r s p) (pq : Palette r s q) (px : p.1 = 0) (qx : q.1 ≠ 0)
    (qy : 0 < q.2) (n : normSq q = 1/4) (edge : sumSq p q = 1) : False := by
  have difference := axis_difference pp pq px qx
  rw [n] at difference
  unfold normSq at n
  unfold sumSq at edge
  rw [px] at edge
  have ordinate : q.2^2 = 1/4-(p.2^2-1/4)^2 := by rw [difference]; linarith
  have cross : 2*p.2*q.2 = 3/4-p.2^2 := by nlinarith
  have factor : (p.2^2-1/4)*(p.2^2-3/4)*(p.2^2+3/4) = 0 := calc
    _ = ((3/4-p.2^2)^2 - 4*p.2^2*(1/4-(p.2^2-1/4)^2))/4 := by ring
    _ = 0 := by rw [← ordinate,← cross] <;> ring
  rcases mul_eq_zero.mp factor with first|negative
  · rcases mul_eq_zero.mp first with small|large
    · rw [small] at difference
      have zero : q.1^2 = 0 := by simpa using difference.symm
      exact qx (by simpa using zero)
    · have val : p.2^2-1/4 = 1/2 := by linarith
      rw [val] at difference
      have zero : q.2^2 = 0 := by nlinarith
      have y : q.2 = 0 := by simpa using zero
      linarith
  · nlinarith [sq_nonneg p.2]

private theorem mixed_axis_edges {r s : ℝ} {p q a b : Point}
    (pp : Palette r s p) (pq : Palette r s q) (pa : Palette r s a)
    (px : p.1 = 0) (bx : b.1 = 0) (qx : q.1 ≠ 0) (ax : a.1 ≠ 0)
    (py : 0 < p.2) (qy : 0 < q.2) (ay : 0 < a.2) (byPos : 0 < b.2)
    (interiorX : -1/2 < q.1 ∧ q.1 < 1/2)
    (first : sumSq p q = 1) (second : sumSq a b = 1)
    (axisCap : sumSq p b ≤ 1) (cornerCap : sumSq a q ≤ 1) : False := by
  obtain ⟨_,sameY⟩ := off_point_heights pa pq ax qx ay qy
  have sameX := (off_axis pa ax).1.trans (off_axis pq qx).1.symm
  unfold sumSq at first second axisCap cornerCap
  rw [px] at first
  rw [bx,sameY] at second
  rw [px,bx] at axisCap
  rw [sameY] at cornerCap
  have square : (p.2+q.2)^2 = (b.2+q.2)^2 := by nlinarith
  have height : p.2 = b.2 := by
    rcases sq_equal square with h|h <;> linarith
  rw [← height] at axisCap
  have halfP : p.2 ≤ 1/2 := sq_bound (by norm_num) (by nlinarith)
  have halfQ : q.2 ≤ 1/2 := sq_bound (by norm_num) (by nlinarith [sq_nonneg (a.1+q.1)])
  have fullP := sq_monotone py.le halfP
  have fullQ := sq_monotone qy.le halfQ
  let width := |q.1|
  have wpos : 0 < width := abs_pos.mpr qx
  have upper : width < 1/2 := abs_lt.mpr ⟨by linarith [interiorX.1],interiorX.2⟩
  have widthSq : width^2 = q.1^2 := sq_abs q.1
  have diff := axis_difference pp pq px qx
  rw [← widthSq] at diff
  unfold normSq at diff
  have bound : p.2+q.2 ≤ 1-width := by
    rcases sq_equal diff with h|h
    · have small : q.2 ≤ 1/2-width := sq_bound (by linarith) (by nlinarith)
      linarith
    · have small : p.2 ≤ 1/2-width := sq_bound (by linarith) (by nlinarith)
      linarith
  have squares := sq_monotone (show 0 ≤ p.2+q.2 by linarith) bound
  have strict := mul_pos wpos (show 0 < 1-width by linarith)
  nlinarith


private theorem off_in_two {r s : ℝ} {a q b : Point}
    (pa : Palette r s a) (pq : Palette r s q) (pb : Palette r s b)
    (ax : a.1 ≠ 0) (qx : q.1 ≠ 0) (bx : b.1 ≠ 0)
    (ay : 0 < a.2) (qy : 0 < q.2) (byPos : 0 < b.2)
    (distinct : q ≠ b) : a = q ∨ a = b := by
  obtain ⟨aq,aqy⟩ := off_point_heights pa pq ax qx ay qy
  obtain ⟨ab,aby⟩ := off_point_heights pa pb ax bx ay byPos
  rcases aq with h|h
  · exact Or.inl (Prod.ext h aqy)
  · rcases ab with k|k
    · exact Or.inr (Prod.ext k aby)
    · exact (distinct (Prod.ext (by linarith) (aqy.symm.trans aby))).elim

private theorem pos_square_one {x : ℝ} (positive : 0 < x) (h : x^2 = 1) : x = 1 := by
  have eq : x^2 = (1:ℝ)^2 := by simpa using h
  rcases sq_equal eq with e|e <;> linarith

private theorem square_double {p q : Point} (n : normSq p = normSq q) :
    sumSq p q ≤ 4*normSq p := by
  unfold normSq at n ⊢
  unfold sumSq
  nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]

private theorem sumSq_self (p : Point) : sumSq p p = 4*normSq p := by
  unfold sumSq normSq
  ring

private theorem upper_axis_impossible {r s : ℝ} {p a q b : Point}
    (pp : Palette r s p) (pa : Palette r s a) (pq : Palette r s q) (pb : Palette r s b)
    (py : 0 < p.2) (ay : 0 < a.2) (qy : 0 < q.2) (byPos : 0 < b.2)
    (iQ : -1/2 < q.1 ∧ q.1 < 1/2) (px : p.1 = 0) (uNe : column p ≠ column a)
    (vNe : column q ≠ column b) (first : sumSq p q = 1) (second : sumSq a b = 1)
    (PB : sumSq p b ≤ 1) (AQ : sumSq a q ≤ 1) : False := by
  have ax : a.1 ≠ 0 := fun e => uNe (((column_axis p).mpr px).trans ((column_axis a).mpr e).symm)
  by_cases qx : q.1 = 0
  · have bx : b.1 ≠ 0 := fun e => vNe (((column_axis q).mpr qx).trans ((column_axis b).mpr e).symm)
    have first' := first
    unfold sumSq at first'
    rw [px,qx] at first'
    have height : p.2+q.2 = 1 := pos_square_one (by linarith) (by nlinarith)
    obtain ⟨xx,yy⟩ := off_point_heights pa pb ax bx ay byPos
    rcases xx with x|x
    · have ab : a = b := Prod.ext x yy
      rw [← ab,sumSq_self] at second
      have n := (off_axis pa ax).2
      have rs : r+s=1 := by linarith
      have collapse := axis_collapse rs height (axis_radius pp px) (axis_radius pq qx)
      have bad := (off_axis pa ax).1
      rw [collapse] at bad
      exact ax (by simpa using bad)
    · unfold sumSq at second
      rw [x,yy] at second
      have twice : 2*b.2 = 1 := pos_square_one (by linarith) (by nlinarith)
      have half : b.2 = 1/2 := by linarith
      have bb : 0 < b.1^2 := by positivity
      have aa : 0 < a.1^2 := by positivity
      by_cases high : 1/2 ≤ p.2
      · have rise := sq_monotone (show (0:ℝ) ≤ 1 by norm_num)
          (show (1:ℝ) ≤ p.2+b.2 by linarith)
        unfold sumSq at PB
        rw [px] at PB
        nlinarith
      · have rise := sq_monotone (show (0:ℝ) ≤ 1 by norm_num)
          (show (1:ℝ) ≤ a.2+q.2 by linarith)
        unfold sumSq at AQ
        rw [qx] at AQ
        nlinarith
  · by_cases bx : b.1 = 0
    · exact mixed_axis_edges pp pq pa px bx qx ax py qy ay byPos iQ first second PB AQ
    · have ne : q ≠ b := fun e => vNe (congrArg column e)
      have eqs := off_in_two pa pq pb ax qx bx ay qy byPos ne
      have nAB := (off_axis pa ax).2.trans (off_axis pb bx).2.symm
      have upper : 4*normSq a ≤ 1 := by
        rcases eqs with eq|eq
        · rw [← eq,sumSq_self] at AQ
          exact AQ
        · rw [← eq,sumSq_self] at second
          exact second.le
      have lower := (square_double nAB)
      rw [second] at lower
      have sameNorm := (off_axis pq qx).2.trans (off_axis pa ax).2.symm
      have n : normSq q = 1/4 := by linarith
      exact axis_no_circular_edge pp pq px qx qy n first

private theorem two_oriented_off {r s : ℝ} {u v : Fin 2 → Point}
    (ui : Function.Injective u) (vi : Function.Injective v)
    (uy : ∀ i, 0 < (u i).2) (vy : ∀ i, 0 < (v i).2)
    (vx : ∀ i, -1/2 < (v i).1 ∧ (v i).1 < 1/2)
    (pu : ∀ i, Palette r s (u i)) (pv : ∀ i, Palette r s (v i))
    (edge : ∀ i, sumSq (u i) (v i) = 1) (cap : ∀ i j, sumSq (u i) (v j) ≤ 1) :
    ∀ i, (u i).1 ≠ 0 := by
  have uc := column_injective ui uy vy pu edge cap
  have vc := column_injective vi vy uy pv
    (fun i => (sumSq_comm _ _).trans (edge i))
    (fun i j => (sumSq_comm _ _).le.trans (cap j i))
  intro i px
  obtain ⟨j,ij⟩ : ∃ j : Fin 2, i ≠ j := by fin_cases i <;> decide
  exact upper_axis_impossible (pu i) (pu j) (pv i) (pv j) (uy i) (uy j) (vy i) (vy j)
    (vx i) px (fun e => ij (uc e)) (fun e => ij (vc e)) (edge i) (edge j) (cap i j) (cap j i)

/-- Two disjoint additional diameter edges in one two-radius bank are both antipodal
    about the midpoint of the pins. Their two squared spoke lengths sum to one. -/
theorem two_oriented_rigidity {r s : ℝ} {u v : Fin 2 → Point}
    (ui : Function.Injective u) (vi : Function.Injective v)
    (uy : ∀ i, 0 < (u i).2) (vy : ∀ i, 0 < (v i).2)
    (ux : ∀ i, -1/2 < (u i).1 ∧ (u i).1 < 1/2)
    (vx : ∀ i, -1/2 < (v i).1 ∧ (v i).1 < 1/2)
    (pu : ∀ i, Palette r s (u i)) (pv : ∀ i, Palette r s (v i))
    (edge : ∀ i, sumSq (u i) (v i) = 1) (cap : ∀ i j, sumSq (u i) (v j) ≤ 1) :
    r+s=1 ∧ ∀ i, u i = v i := by
  have uOff := two_oriented_off ui vi uy vy vx pu pv edge cap
  have vOff := two_oriented_off vi ui vy uy ux pv pu
    (fun i => (sumSq_comm _ _).trans (edge i))
    (fun i j => (sumSq_comm _ _).le.trans (cap j i))
  have neq : v 0 ≠ v 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (vi e)
  have radius (i : Fin 2) : normSq (u i) = 1/4 := by
    have upper : 4*normSq (u i) ≤ 1 := by
      rcases off_in_two (pu i) (pv 0) (pv 1) (uOff i) (vOff 0) (vOff 1)
          (uy i) (vy 0) (vy 1) neq with eq|eq
      · have bound := cap i 0
        rw [← eq,sumSq_self] at bound
        exact bound
      · have bound := cap i 1
        rw [← eq,sumSq_self] at bound
        exact bound
    have same := (off_axis (pu i) (uOff i)).2.trans (off_axis (pv i) (vOff i)).2.symm
    have lower := square_double same
    rw [edge i] at lower
    linarith
  constructor
  · have n := (off_axis (pu 0) (uOff 0)).2
    linarith [radius 0]
  · intro i
    have n := radius i
    have m := (off_axis (pv i) (vOff i)).2.trans (off_axis (pu i) (uOff i)).2.symm
    have e := edge i
    apply zero_squareDist
    unfold normSq at n m
    unfold sumSq at e
    unfold squareDist
    nlinarith


private theorem two_coordinate_rigidity (S : Finset Point) (Pmem : leftPin ∈ S) (Qmem : rightPin ∈ S)
    (diam : ∀ p ∈ S, ∀ q ∈ S, squareDist p q ≤ 1) (r s : ℝ)
    (a : (Fin 2 × Bool) ↪ Point) (inside : ∀ k, a k ∈ S)
    (pins : ∀ k, a k ≠ leftPin ∧ a k ≠ rightPin) (pal : ∀ k, Palette r s (a k))
    (edge : ∀ i, squareDist (a (i,false)) (a (i,true)) = 1) :
    r+s=1 ∧ ∀ i, a (i,false) + a (i,true) = 0 := by
  have L (k) := diam (a k) (inside k) leftPin Pmem
  have R (k) := diam (a k) (inside k) rightPin Qmem
  have x (k) := interior (pins k).1 (pins k).2 (L k) (R k)
  have orient : ∀ i, ∃ b : Bool, 0 < (a (i,b)).2 ∧ (a (i,!b)).2 < 0 := by
    intro i
    rcases opposite_ordinates (x (i,false)) (x (i,true))
      (L (i,false)) (R (i,false)) (L (i,true)) (R (i,true)) (edge i) with h|h
    · exact ⟨false,h.1,h.2⟩
    · exact ⟨true,h.2,h.1⟩
  choose b upper lower using orient
  let u : Fin 2 → Point := fun i => a (i,b i)
  let v : Fin 2 → Point := fun i => turn (a (i,!(b i)))
  have oriented : r+s=1 ∧ ∀ i, u i = v i := by
    apply two_oriented_rigidity (u := u) (v := v) (r := r) (s := s)
    · exact fun i j h => congrArg Prod.fst (a.injective h)
    · exact fun i j h => congrArg Prod.fst (a.injective (turn_injective h))
    · exact upper
    · exact fun i => neg_pos.mpr (lower i)
    · exact fun i => x (i,b i)
    · intro i
      have bounds := x (i,!(b i))
      change -1/2 < -(a (i,!(b i))).1 ∧ -(a (i,!(b i))).1 < 1/2
      constructor <;> linarith [bounds.1,bounds.2]
    · exact fun i => pal (i,b i)
    · exact fun i => palette_turn (pal (i,!(b i)))
    · intro i
      change sumSq (a (i,b i)) (turn (a (i,!(b i)))) = 1
      rw [sumSq_turn]
      cases h : b i with
      | false => exact edge i
      | true => exact (squareDist_comm _ _).trans (edge i)
    · intro i j
      change sumSq (a (i,b i)) (turn (a (j,!(b j)))) ≤ 1
      rw [sumSq_turn]
      exact diam _ (inside _) _ (inside _)
  refine ⟨oriented.1,?_⟩
  intro i
  have e := oriented.2 i
  change a (i,b i) = -a (i,!(b i)) at e
  cases h : b i with
  | false =>
    have hEq : a (i,false) = -a (i,true) := by simpa only [h] using e
    exact eq_neg_iff_add_eq_zero.mp hEq
  | true =>
    have hEq : a (i,true) = -a (i,false) := by simpa only [h] using e
    exact (add_comm _ _).trans (eq_neg_iff_add_eq_zero.mp hEq)

private def adapt (p q : Point) (d : ℝ) (x : Point) : Point :=
  (((x.1-p.1)*(q.1-p.1)+(x.2-p.2)*(q.2-p.2))/d - 1/2,
   ((q.1-p.1)*(x.2-p.2)-(q.2-p.2)*(x.1-p.1))/d)

private theorem adapt_square {d : ℝ} (d0 : d ≠ 0) (p q x y : Point) :
    squareDist (adapt p q d x) (adapt p q d y) * d^2 =
      squareDist p q * squareDist x y := by
  dsimp [squareDist,adapt]
  field_simp [d0] <;> ring

private theorem adapt_left (p q : Point) (d : ℝ) : adapt p q d p = leftPin := by
  apply Prod.ext <;> simp [adapt,leftPin] <;> ring

private theorem adapt_reflect {p q : Point} {d : ℝ} (d0 : d ≠ 0)
    (len : squareDist p q = d) (y : Point) :
    adapt p q d (p+q-y) = -adapt p q d y := by
  unfold squareDist at len
  apply Prod.ext
  · dsimp [adapt]
    field_simp [d0] <;> nlinarith only [len]
  · dsimp [adapt]
    field_simp [d0] <;> ring

private theorem adapt_right {p q : Point} {d : ℝ} (d0 : d ≠ 0) (len : squareDist p q = d) :
    adapt p q d q = rightPin := by
  have h := adapt_reflect d0 len p
  rw [add_sub_cancel_left,adapt_left] at h
  exact h.trans (by apply Prod.ext <;> norm_num [leftPin,rightPin])


/-- In the original Euclidean coordinates, any two disjoint further diameters in a common
    two-radius observer bank share the midpoint of the pins. For ordinary spoke distances,
    the sum of the two squared radii is the squared diameter of the set. -/
theorem two_at_diameter_pins (S : Finset Plane) (P Q : Plane)
    (Pmem : P ∈ S) (Qmem : Q ∈ S) (distinct : P ≠ Q)
    (diam : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ dist P Q) (r s : ℝ)
    (a : (Fin 2 × Bool) ↪ Plane) (inside : ∀ k, a k ∈ S)
    (pins : ∀ k, a k ≠ P ∧ a k ≠ Q)
    (pal : ∀ k, (dist (a k) P = r ∨ dist (a k) P = s) ∧
      (dist (a k) Q = r ∨ dist (a k) Q = s))
    (edge : ∀ i, dist (a (i,false)) (a (i,true)) = dist P Q) :
    r^2+s^2=dist P Q^2 ∧ ∀ i, a (i,false) + a (i,true) = P+Q := by
  classical
  let d := dist P Q ^ 2
  have hd : 0 < d := pow_pos (dist_pos.mpr distinct) 2
  have len : squareDist (xy P) (xy Q) = d := squareDist_xy P Q
  let f := fun x : Plane => adapt (xy P) (xy Q) d (xy x)
  have measure (x y : Plane) : squareDist (f x) (f y) = dist x y^2/d := by
    have eq := adapt_square hd.ne' (xy P) (xy Q) (xy x) (xy y)
    rw [len,squareDist_xy] at eq
    change squareDist (f x) (f y)*d^2 = d*dist x y^2 at eq
    apply (eq_div_iff hd.ne').mpr
    apply mul_right_cancel₀ hd.ne'
    nlinarith only [eq]
  have inj : Function.Injective f := by
    intro x y h
    have eq := measure x y
    rw [h] at eq
    have z : dist x y^2/d = 0 := by simpa [squareDist] using eq.symm
    have zz := (div_eq_iff hd.ne').mp z
    exact dist_eq_zero.mp (by simpa using zz)
  have fp : f P = leftPin := adapt_left _ _ _
  have fq : f Q = rightPin := adapt_right hd.ne' len
  let T := S.image f
  let A : (Fin 2 × Bool) ↪ Point := a.trans ⟨f,inj⟩
  have mem {x : Plane} (hx : x ∈ S) : f x ∈ T := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have choices {x : ℝ} (h : x = r ∨ x = s) : x^2/d = r^2/d ∨ x^2/d = s^2/d :=
    h.imp (congrArg (fun z : ℝ => z^2/d)) (congrArg (fun z : ℝ => z^2/d))
  have oriented : r^2/d + s^2/d = 1 ∧ ∀ i, A (i,false) + A (i,true) = 0 := by
    refine two_coordinate_rigidity T (fp ▸ mem Pmem) (fq ▸ mem Qmem) ?_
      (r^2/d) (s^2/d) A (fun k => mem (inside k)) ?_ ?_ ?_
    · intro p hp q hq
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
      rw [measure]
      exact (div_le_one hd).mpr (sq_monotone dist_nonneg (diam x hx y hy))
    · exact fun k => ⟨fun h => (pins k).1 (inj (h.trans fp.symm)),
        fun h => (pins k).2 (inj (h.trans fq.symm))⟩
    · intro k
      change Palette (r^2/d) (s^2/d) (f (a k))
      unfold Palette
      simp only [← fp,← fq,measure]
      exact ⟨choices (pal k).1,choices (pal k).2⟩
    · intro i
      change squareDist (f (a (i,false))) (f (a (i,true))) = 1
      rw [measure,edge i]
      exact div_self hd.ne'
  constructor
  · have h := oriented.1
    rw [← add_div] at h
    have eq := (div_eq_iff hd.ne').mp h
    simpa using eq
  · intro i
    have eq : f (a (i,false)) = -f (a (i,true)) := eq_neg_iff_add_eq_zero.mpr (oriented.2 i)
    have opposite : f (P+Q-a (i,true)) = -f (a (i,true)) :=
      adapt_reflect hd.ne' len (xy (a (i,true)))
    exact eq_sub_iff_add_eq.mp (inj (eq.trans opposite.symm))


private theorem norm_pos_of_nonzero {p : Point} (ne : p ≠ 0) : 0 < normSq p := by
  by_contra! small
  unfold normSq at small
  have xx : p.1^2 = 0 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  have yy : p.2^2 = 0 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  exact ne (Prod.ext (by simpa using xx) (by simpa using yy))

private theorem same_circle_shadow {u v c : Point} {r : ℝ}
    (r0 : 0 ≤ r) (r1 : r ≤ 1) (ur : normSq u = r^2) (vr : normSq v = r^2)
    (vx : 0 ≤ v.1) (vy : 0 < v.2) (order : v.2 < u.2)
    (c0 : normSq c ≤ 1) (c1 : squareDist c (1,0) ≤ 1) (ne : c ≠ 0)
    (cu : squareDist c u ≤ 1) : squareDist c v < 1 := by
  have cpos := norm_pos_of_nonzero ne
  unfold normSq at c0 cpos
  change (c.1-1)^2 + (c.2-0)^2 ≤ 1 at c1
  have cx : 0 < c.1 := by nlinarith only [cpos,c1]
  have rcap : (c.1-r)^2+c.2^2 ≤ 1 := by
    have atP := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr c0)
    have atQ := mul_nonneg r0 (sub_nonneg.mpr c1)
    have bound := mul_nonneg r0 (sub_nonneg.mpr r1)
    nlinarith only [atP,atQ,bound]
  have uy : 0 < u.2 := by linarith
  let t := v.2/u.2
  have t0 : 0 < t := div_pos vy uy
  have t1 : t < 1 := (div_lt_one uy).mpr order
  have ty : t*u.2 = v.2 := (eq_div_iff uy.ne').mp (rfl : t = v.2/u.2)
  let z := (1-t)*r+t*u.1
  have chord : z^2 + (t*u.2)^2 =
      (1-t)*r^2+t*normSq u-t*(1-t)*((r-u.1)^2+u.2^2) := by
    dsimp only [z,normSq]
    ring
  rw [ur,ty] at chord
  have up : 0 < u.2^2 := by positivity
  have cpos' : 0 < (r-u.1)^2+u.2^2 := by nlinarith only [sq_nonneg (r-u.1),up]
  have inner : z^2+v.2^2 < r^2 := by
    nlinarith only [chord,mul_pos (mul_pos t0 (sub_pos.mpr t1)) cpos']
  unfold normSq at ur vr
  have beyond : z < v.1 := by
    by_contra! le
    nlinarith only [sq_monotone vx le,inner,vr]
  have identity : squareDist c v = (1-t)*((c.1-r)^2+c.2^2) +
      t*squareDist c u - 2*c.1*(v.1-z) := by
    dsimp only [z,squareDist]
    linear_combination vr - t*ur + 2*c.2*ty
  have average : (1-t)*((c.1-r)^2+c.2^2)+t*squareDist c u ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr t1.le) (sub_nonneg.mpr rcap),
      mul_nonneg t0.le (sub_nonneg.mpr cu)]
  nlinarith only [identity,average,mul_pos cx (sub_pos.mpr beyond)]

/-- In coordinates P=(0,0), Q=(1,0), all upper endpoints of diameters with partners
    distinct from P have different squared distances to P. -/
theorem upper_spoke_injective {ι : Type*} (S : Finset Point) (Pmem : (0:Point) ∈ S)
    (Qmem : (1,0) ∈ S) (diam : ∀ p ∈ S, ∀ q ∈ S, squareDist p q ≤ 1)
    (u c : ι → Point) (ui : Function.Injective u)
    (us : ∀ i, u i ∈ S) (cs : ∀ i, c i ∈ S) (upper : ∀ i, 0 < (u i).2)
    (other : ∀ i, c i ≠ 0) (edges : ∀ i, squareDist (c i) (u i) = 1) :
    Function.Injective (fun i => normSq (u i)) := by
  have atOrigin (p : Point) : squareDist p 0 = normSq p := by simp [squareDist,normSq]
  have lens (i : ι) : 0 ≤ (u i).1 := by
    have ld := diam (u i) (us i) (1,0) Qmem
    change ((u i).1-1)^2 + ((u i).2-0)^2 ≤ 1 at ld
    nlinarith only [ld,sq_nonneg (u i).1,sq_nonneg (u i).2]
  intro i j eq
  change normSq (u i) = normSq (u j) at eq
  let r := Real.sqrt (normSq (u i))
  have rr : r^2 = normSq (u i) := Real.sq_sqrt (by
    unfold normSq
    exact add_nonneg (sq_nonneg _) (sq_nonneg _))
  have rs : r^2 = normSq (u j) := rr.trans eq
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r1 : r ≤ 1 := by
    apply sq_bound zero_le_one
    have cap := diam (u i) (us i) 0 Pmem
    rw [atOrigin] at cap
    nlinarith only [rr,cap]
  have capC (k : ι) : normSq (c k) ≤ 1 := (atOrigin (c k)).ge.trans (diam (c k) (cs k) 0 Pmem)
  rcases lt_trichotomy (u i).2 (u j).2 with h|h|h
  · have below := same_circle_shadow r0 r1 rs.symm rr.symm (lens i) (upper i) h
      (capC i) (diam _ (cs i) _ Qmem) (other i) (diam _ (cs i) _ (us j))
    exact (ne_of_lt below (edges i)).elim
  · apply ui
    refine Prod.ext ?_ h
    unfold normSq at eq
    rw [h] at eq
    have sameX : (u i).1^2 = (u j).1^2 := by linarith
    rcases sq_equal sameX with e|e <;> linarith [lens i,lens j]
  · have below := same_circle_shadow r0 r1 rr.symm rs.symm (lens j) (upper j) h
      (capC j) (diam _ (cs j) _ Qmem) (other j) (diam _ (cs j) _ (us i))
    exact (ne_of_lt below (edges j)).elim



private def nearPin (right : Bool) : Point := if right then rightPin else leftPin
private def farPin (right : Bool) : Point := if right then leftPin else rightPin
private def spokeFrame (right lower : Bool) (p : Point) : Point :=
  (if right then 1/2-p.1 else p.1+1/2, if lower then -p.2 else p.2)

private theorem frame_square (right lower : Bool) (p q : Point) :
    squareDist (spokeFrame right lower p) (spokeFrame right lower q) = squareDist p q := by
  cases right <;> cases lower <;> dsimp [spokeFrame,squareDist] <;> ring

private theorem frame_injective (right lower : Bool) : Function.Injective (spokeFrame right lower) := by
  intro p q h
  apply zero_squareDist
  rw [← frame_square right lower p q,h]
  simp [squareDist]

private theorem frame_near (right lower : Bool) : spokeFrame right lower (nearPin right) = 0 := by
  cases right <;> cases lower <;> apply Prod.ext <;> norm_num [spokeFrame,nearPin,leftPin,rightPin]

private theorem frame_far (right lower : Bool) : spokeFrame right lower (farPin right) = (1,0) := by
  cases right <;> cases lower <;> apply Prod.ext <;> norm_num [spokeFrame,farPin,leftPin,rightPin]

/-- Choose the positive-ordinate endpoint of every further diameter in the normalized chart. -/
theorem oriented_indices {ι : Type*} (S : Finset Point) (Pmem : leftPin ∈ S)
    (Qmem : rightPin ∈ S) (diam : ∀ p ∈ S, ∀ q ∈ S, squareDist p q ≤ 1)
    (a : (ι × Bool) ↪ Point) (inside : ∀ k, a k ∈ S)
    (pins : ∀ k, a k ≠ leftPin ∧ a k ≠ rightPin)
    (edge : ∀ i, squareDist (a (i,false)) (a (i,true)) = 1) :
    ∃ b : ι → Bool, ∀ i, 0 < (a (i,b i)).2 ∧ (a (i,!(b i))).2 < 0 := by
  have L (k) := diam (a k) (inside k) leftPin Pmem
  have R (k) := diam (a k) (inside k) rightPin Qmem
  have x (k) := interior (pins k).1 (pins k).2 (L k) (R k)
  have pair (i : ι) : ∃ b : Bool, 0 < (a (i,b)).2 ∧ (a (i,!b)).2 < 0 := by
    rcases opposite_ordinates (x (i,false)) (x (i,true))
      (L (i,false)) (R (i,false)) (L (i,true)) (R (i,true)) (edge i) with h|h
    · exact ⟨false,h.1,h.2⟩
    · exact ⟨true,h.2,h.1⟩
  choose b hb using pair
  exact ⟨b,hb⟩

private theorem selected_spokes_injective {ι : Type*} (S : Finset Point) (Pmem : leftPin ∈ S)
    (Qmem : rightPin ∈ S) (diam : ∀ p ∈ S, ∀ q ∈ S, squareDist p q ≤ 1)
    (a : (ι × Bool) ↪ Point) (inside : ∀ k, a k ∈ S)
    (pins : ∀ k, a k ≠ leftPin ∧ a k ≠ rightPin)
    (edge : ∀ i, squareDist (a (i,false)) (a (i,true)) = 1)
    (right below : Bool) (b : ι → Bool) (upper : ∀ i, 0 < (spokeFrame right below (a (i,b i))).2) :
    Function.Injective (fun i => squareDist (a (i,b i)) (nearPin right)) := by
  classical
  let shift := spokeFrame right below
  let T := S.image shift
  have fp : shift (nearPin right) = 0 := frame_near right below
  have fq : shift (farPin right) = (1,0) := frame_far right below
  have L : nearPin right ∈ S := by cases right <;> first | exact Pmem | exact Qmem
  have R : farPin right ∈ S := by cases right <;> first | exact Pmem | exact Qmem
  have excluded (k) : a k ≠ nearPin right := by cases right <;> first | exact (pins k).1 | exact (pins k).2
  have mem {x : Point} (hx : x ∈ S) : shift x ∈ T := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  let u := fun i => shift (a (i,b i))
  let c := fun i => shift (a (i,!(b i)))
  have au : Function.Injective u := fun i j h => congrArg Prod.fst (a.injective (frame_injective right below h))
  have cap : ∀ x ∈ T, ∀ y ∈ T, squareDist x y ≤ 1 := by
    intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    change squareDist (spokeFrame right below _) (spokeFrame right below _) ≤ 1
    rw [frame_square]
    exact diam _ hv _ hw
  have ei (i : ι) : squareDist (c i) (u i) = 1 := by
    change squareDist (shift (a (i,!(b i)))) (shift (a (i,b i))) = 1
    change squareDist (spokeFrame right below _) (spokeFrame right below _) = 1
    rw [frame_square]
    cases h : b i with
    | false => exact (squareDist_comm _ _).trans (edge i)
    | true => exact edge i
  have inj := upper_spoke_injective T (fp ▸ mem L) (fq ▸ mem R) cap u c au
    (fun i => mem (inside _)) (fun i => mem (inside _)) upper
    (fun i h => excluded _ (frame_injective right below (h.trans fp.symm))) ei
  have spoke (x : Point) : normSq (shift x) = squareDist x (nearPin right) := calc
    _ = squareDist (shift x) 0 := by simp [normSq,squareDist]
    _ = squareDist (shift x) (shift (nearPin right)) := by rw [fp]
    _ = _ := frame_square right below x (nearPin right)
  intro i j h
  apply inj
  change normSq (shift (a (i,b i))) = normSq (shift (a (j,b j)))
  rw [spoke,spoke]
  exact h

/-- Normalize any two distinct Euclidean pins and preserve squared distances up to their common scale. -/
theorem native_chart (P Q : Plane) (distinct : P ≠ Q) :
    ∃ f : Plane → Point, Function.Injective f ∧ f P = leftPin ∧ f Q = rightPin ∧
      (∀ x y, squareDist (f x) (f y) = dist x y^2 / dist P Q^2) ∧
      ∀ y, f (P+Q-y) = -f y := by
  let d := dist P Q^2
  have hd : 0 < d := pow_pos (dist_pos.mpr distinct) 2
  have len : squareDist (xy P) (xy Q) = d := squareDist_xy P Q
  let f := fun x : Plane => adapt (xy P) (xy Q) d (xy x)
  have measure (x y : Plane) : squareDist (f x) (f y) = dist x y^2/d := by
    have eq := adapt_square hd.ne' (xy P) (xy Q) (xy x) (xy y)
    rw [len,squareDist_xy] at eq
    change squareDist (f x) (f y)*d^2 = d*dist x y^2 at eq
    apply (eq_div_iff hd.ne').mpr
    apply mul_right_cancel₀ hd.ne'
    nlinarith only [eq]
  have inj : Function.Injective f := by
    intro x y h
    have eq := measure x y
    rw [h] at eq
    have z : dist x y^2/d = 0 := by simpa [squareDist] using eq.symm
    have zz := (div_eq_iff hd.ne').mp z
    exact dist_eq_zero.mp (by simpa using zz)
  exact ⟨f,inj,adapt_left _ _ _,adapt_right hd.ne' len,measure,
    fun y => adapt_reflect hd.ne' len (xy y)⟩


/-- For every matching of further diameters there is one common choice of endpoints, one
    from each edge, such that the distances to P are all different and the distances to Q
    are all different. Both assertions also hold for the complementary endpoints. -/
theorem diameter_spokes_injective {ι : Type*} (S : Finset Plane) (P Q : Plane)
    (Pmem : P ∈ S) (Qmem : Q ∈ S) (distinct : P ≠ Q)
    (diam : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ dist P Q)
    (a : (ι × Bool) ↪ Plane) (inside : ∀ k, a k ∈ S)
    (pins : ∀ k, a k ≠ P ∧ a k ≠ Q)
    (edge : ∀ i, dist (a (i,false)) (a (i,true)) = dist P Q) :
    ∃ b : ι → Bool, Function.Injective (fun i => dist (a (i,b i)) P) ∧
      Function.Injective (fun i => dist (a (i,b i)) Q) ∧
      Function.Injective (fun i => dist (a (i,!(b i))) P) ∧
      Function.Injective (fun i => dist (a (i,!(b i))) Q) := by
  classical
  obtain ⟨f,inj,fp,fq,measure,_⟩ := native_chart P Q distinct
  let T := S.image f
  let A : (ι × Bool) ↪ Point := a.trans ⟨f,inj⟩
  have mem {x : Plane} (hx : x ∈ S) : f x ∈ T := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have L : leftPin ∈ T := fp ▸ mem Pmem
  have R : rightPin ∈ T := fq ▸ mem Qmem
  have hd : 0 < dist P Q^2 := pow_pos (dist_pos.mpr distinct) 2
  have cap : ∀ p ∈ T, ∀ q ∈ T, squareDist p q ≤ 1 := by
    intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    rw [measure]
    exact (div_le_one hd).mpr (sq_monotone dist_nonneg (diam v hv w hw))
  have members (k) : A k ∈ T := mem (inside k)
  have separate (k) : A k ≠ leftPin ∧ A k ≠ rightPin :=
    ⟨fun h => (pins k).1 (inj (h.trans fp.symm)),fun h => (pins k).2 (inj (h.trans fq.symm))⟩
  have diameters (i) : squareDist (A (i,false)) (A (i,true)) = 1 := by
    change squareDist (f (a (i,false))) (f (a (i,true))) = 1
    rw [measure,edge i]
    exact div_self hd.ne'
  obtain ⟨b,sides⟩ := oriented_indices T L R cap A members separate diameters
  have native (right below : Bool) (c : ι → Bool)
      (positive : ∀ i, 0 < (spokeFrame right below (A (i,c i))).2) :
      Function.Injective (fun i => dist (a (i,c i)) (if right then Q else P)) := by
    have si := selected_spokes_injective T L R cap A members separate diameters right below c positive
    have near : f (if right then Q else P) = nearPin right := by
      cases right <;> first | exact fp | exact fq
    intro i j eq
    apply si
    change squareDist (f (a (i,c i))) (nearPin right) =
      squareDist (f (a (j,c j))) (nearPin right)
    rw [← near,measure,measure]
    exact congrArg (fun t : ℝ => t^2/dist P Q^2) eq
  exact ⟨b,native false false b (fun i => (sides i).1),native true false b (fun i => (sides i).1),
    native false true (fun i => !(b i)) (fun i => neg_pos.mpr (sides i).2),
    native true true (fun i => !(b i)) (fun i => neg_pos.mpr (sides i).2)⟩

/-- Each distinct spoke radius at a single pin can account for at most one further
    disjoint diameter. This numerical consequence has no restriction on the palette size. -/
theorem diameter_matching_le_spoke_palette (S : Finset Plane) (P Q : Plane)
    (Pmem : P ∈ S) (Qmem : Q ∈ S) (distinct : P ≠ Q)
    (diam : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ dist P Q) (k : ℕ)
    (a : (Fin k × Bool) ↪ Plane) (inside : ∀ t, a t ∈ S)
    (pins : ∀ t, a t ≠ P ∧ a t ≠ Q)
    (edge : ∀ i, dist (a (i,false)) (a (i,true)) = dist P Q)
    (palette : Finset ℝ) (allowed : ∀ t, dist (a t) P ∈ palette) : k ≤ palette.card := by
  classical
  obtain ⟨b,first,_⟩ := diameter_spokes_injective S P Q Pmem Qmem distinct diam a inside pins edge
  let f : Fin k → ↥palette := fun i => ⟨dist (a (i,b i)) P,allowed _⟩
  have inj : Function.Injective f := fun i j h => first (congrArg Subtype.val h)
  simpa using Fintype.card_le_of_injective f inj


private theorem saturated_sum {k : ℕ} (palette : Finset ℝ) (size : palette.card = k)
    (f : Fin k → ℝ) (inj : Function.Injective f) (mem : ∀ i, f i ∈ palette) :
    (∑ i, (f i)^2) = ∑ x ∈ palette, x^2 := by
  classical
  have cover : Finset.univ.image f = palette := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact mem i
    · rw [Finset.card_image_of_injective _ inj,size]
      simp
  rw [← cover]
  exact (Finset.sum_image (f := fun x : ℝ => x^2) inj.injOn).symm

/-- At saturation each pin sees the entire common palette exactly once on each side.
    On both sides the sum of squared spoke differences therefore vanishes. -/
theorem saturated_spoke_differences (S : Finset Plane) (P Q : Plane)
    (Pmem : P ∈ S) (Qmem : Q ∈ S) (distinct : P ≠ Q)
    (diam : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ dist P Q) (k : ℕ)
    (a : (Fin k × Bool) ↪ Plane) (inside : ∀ t, a t ∈ S)
    (pins : ∀ t, a t ≠ P ∧ a t ≠ Q)
    (edge : ∀ i, dist (a (i,false)) (a (i,true)) = dist P Q)
    (palette : Finset ℝ) (size : palette.card = k)
    (allowed : ∀ t, dist (a t) P ∈ palette ∧ dist (a t) Q ∈ palette) :
    ∃ b : Fin k → Bool,
      (∑ i, (dist (a (i,b i)) P)^2 - (dist (a (i,b i)) Q)^2) = 0 ∧
      (∑ i, (dist (a (i,!(b i))) P)^2 - (dist (a (i,!(b i))) Q)^2) = 0 := by
  classical
  obtain ⟨b,upP,upQ,downP,downQ⟩ :=
    diameter_spokes_injective S P Q Pmem Qmem distinct diam a inside pins edge
  have cancel (c : Fin k → Bool) (p : Function.Injective (fun i => dist (a (i,c i)) P))
      (q : Function.Injective (fun i => dist (a (i,c i)) Q)) :
      (∑ i, (dist (a (i,c i)) P)^2 - (dist (a (i,c i)) Q)^2) = 0 := by
    rw [Finset.sum_sub_distrib,
      saturated_sum palette size _ p (fun i => (allowed (i,c i)).1),
      saturated_sum palette size _ q (fun i => (allowed (i,c i)).2),sub_self]
  exact ⟨b,cancel b upP upQ,cancel (fun i => !(b i)) downP downQ⟩


def dot2 (p q : Point) : ℝ := p.1*q.1+p.2*q.2
def det2 (p q : Point) : ℝ := p.1*q.2-p.2*q.1

theorem opposite_row_difference (m n v w : Point) :
    squareDist (m+v) (n+w) + squareDist (m+v) (n-w) -
      (squareDist (m-v) (n+w) + squareDist (m-v) (n-w)) = 8*dot2 (m-n) v := by
  dsimp [squareDist,dot2] <;> ring

private theorem orthogonal_norm (z v : Point) :
    (dot2 z v)^2+(det2 z v)^2 = normSq z*normSq v := by
  unfold dot2 det2 normSq
  ring

private theorem projection_sign_axis {z v w : Point} (nz : z ≠ 0)
    (length : normSq v = normSq w) (level : (dot2 z v)^2 = (dot2 z w)^2)
    (sign : (0 ≤ dot2 z v*det2 z v) ↔ (0 ≤ dot2 z w*det2 z w)) :
    det2 v w = 0 := by
  have a := orthogonal_norm z v
  have b := orthogonal_norm z w
  rw [length] at a
  have cross : (det2 z v)^2 = (det2 z w)^2 := by linarith
  have product : (dot2 z v*det2 z v)^2 = (dot2 z w*det2 z w)^2 := by
    rw [mul_pow,mul_pow,level,cross]
  have signed : dot2 z v*det2 z v = dot2 z w*det2 z w := by
    rcases sq_equal product with h|h
    · exact h
    · by_cases p : 0 ≤ dot2 z v*det2 z v
      · have q := sign.mp p
        linarith
      · have q : ¬ 0 ≤ dot2 z w*det2 z w := fun t => p (sign.mpr t)
        linarith
  have zero : (dot2 z v*det2 z w-det2 z v*dot2 z w)^2 = 0 := calc
    _ = (dot2 z v)^2*(det2 z w)^2 + (det2 z v)^2*(dot2 z w)^2 -
        2*(dot2 z v*det2 z v)*(dot2 z w*det2 z w) := by ring
    _ = 0 := by rw [level,cross,signed]; ring
  have flat : dot2 z v*det2 z w-det2 z v*dot2 z w = 0 := by simpa using zero
  have d : normSq z*det2 v w = 0 := calc
    _ = dot2 z v*det2 z w-det2 z v*dot2 z w := by unfold dot2 det2 normSq; ring
    _ = 0 := flat
  exact (mul_eq_zero.mp d).resolve_left (ne_of_gt (norm_pos_of_nonzero nz))

/-- Equally long, pairwise nonparallel planar axes have at most two axes per possible
    squared projection on a fixed nonzero vector. Axis orientation is unrestricted. -/
theorem axes_le_twice_projection_levels (k : ℕ) (z : Point) (nz : z ≠ 0)
    (v : Fin k → Point) (length : ∀ i j, normSq (v i) = normSq (v j))
    (distinct : ∀ i j, det2 (v i) (v j) = 0 → i = j) (levels : Finset ℝ)
    (allowed : ∀ i, (dot2 z (v i))^2 ∈ levels) : k ≤ 2*levels.card := by
  classical
  let code : Fin k → ↥levels × Bool := fun i =>
    (⟨(dot2 z (v i))^2,allowed i⟩,decide (0 ≤ dot2 z (v i)*det2 z (v i)))
  have inj : Function.Injective code := by
    intro i j h
    have level := congrArg (fun t : ↥levels × Bool => (t.1 : ℝ)) h
    have sign := congrArg Prod.snd h
    change decide (0 ≤ dot2 z (v i)*det2 z (v i)) = decide (0 ≤ dot2 z (v j)*det2 z (v j)) at sign
    apply distinct i j
    apply projection_sign_axis nz (length i j) level
    constructor
    · intro pi
      by_contra nj
      simp [pi,nj] at sign
    · intro pj
      by_contra ni
      simp [ni,pj] at sign
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective code inj

theorem six_axes_of_three_projections (k : ℕ) (z : Point) (nz : z ≠ 0)
    (v : Fin k → Point) (length : ∀ i j, normSq (v i) = normSq (v j))
    (distinct : ∀ i j, det2 (v i) (v j) = 0 → i = j) (a b c : ℝ)
    (allowed : ∀ i, (dot2 z (v i))^2 = a ∨ (dot2 z (v i))^2 = b ∨ (dot2 z (v i))^2 = c) :
    k ≤ 6 := by
  classical
  let levels : Finset ℝ := {a,b,c}
  have covered (i) : (dot2 z (v i))^2 ∈ levels := by simpa [levels] using allowed i
  have bound := axes_le_twice_projection_levels k z nz v length distinct levels covered
  have first := Finset.card_insert_le a ({b,c} : Finset ℝ)
  have second := Finset.card_insert_le b ({c} : Finset ℝ)
  simp only [Finset.card_singleton] at second
  change k ≤ 2*(insert a (insert b ({c} : Finset ℝ))).card at bound
  omega


private theorem pair_partitions_four : ∀ i j k l : Fin 4,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (({i,j} : Finset (Fin 4)) = {0,1} ∧ ({k,l} : Finset (Fin 4)) = {2,3}) ∨
    (({i,j} : Finset (Fin 4)) = {2,3} ∧ ({k,l} : Finset (Fin 4)) = {0,1}) ∨
    (({i,j} : Finset (Fin 4)) = {0,2} ∧ ({k,l} : Finset (Fin 4)) = {1,3}) ∨
    (({i,j} : Finset (Fin 4)) = {1,3} ∧ ({k,l} : Finset (Fin 4)) = {0,2}) ∨
    (({i,j} : Finset (Fin 4)) = {0,3} ∧ ({k,l} : Finset (Fin 4)) = {1,2}) ∨
    (({i,j} : Finset (Fin 4)) = {1,2} ∧ ({k,l} : Finset (Fin 4)) = {0,3}) := by decide

private def partitionLevel (hue : Fin 4 → ℝ) (a b : Finset (Fin 4)) : ℝ :=
  (((∑ i ∈ a, hue i) - (∑ j ∈ b, hue j))/8)^2

private theorem level_swap (hue : Fin 4 → ℝ) (a b : Finset (Fin 4)) :
    partitionLevel hue a b = partitionLevel hue b a := by
  unfold partitionLevel
  ring

private theorem four_partition_levels (hue : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    let x := partitionLevel hue {σ 0,σ 1} {σ 2,σ 3}
    x = partitionLevel hue {0,1} {2,3} ∨
      x = partitionLevel hue {0,2} {1,3} ∨ x = partitionLevel hue {0,3} {1,2} := by
  dsimp only
  have part := pair_partitions_four (σ 0) (σ 1) (σ 2) (σ 3)
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases part with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
  · exact Or.inl rfl
  · exact Or.inl (level_swap _ _ _)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl (level_swap _ _ _))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr (level_swap _ _ _))

/-- The four actual cross squared distances, in row order, are some permutation of
    the same four global squared hue values. -/
def FourCross (m n v w : Point) (hue : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) : Prop :=
  squareDist (m+v) (n+w) = hue (σ 0) ∧ squareDist (m+v) (n-w) = hue (σ 1) ∧
  squareDist (m-v) (n+w) = hue (σ 2) ∧ squareDist (m-v) (n-w) = hue (σ 3)

private theorem four_row_levels (m n v w : Point) (hue : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (actual : FourCross m n v w hue σ) :
    (dot2 (m-n) v)^2 = partitionLevel hue {0,1} {2,3} ∨
      (dot2 (m-n) v)^2 = partitionLevel hue {0,2} {1,3} ∨
      (dot2 (m-n) v)^2 = partitionLevel hue {0,3} {1,2} := by
  obtain ⟨aa,ab,ba,bb⟩ := actual
  have row := opposite_row_difference m n v w
  rw [aa,ab,ba,bb] at row
  have chosen : (dot2 (m-n) v)^2 = partitionLevel hue {σ 0,σ 1} {σ 2,σ 3} := by
    unfold partitionLevel
    rw [Finset.sum_pair (σ.injective.ne (by decide : (0:Fin 4) ≠ 1)),
      Finset.sum_pair (σ.injective.ne (by decide : (2:Fin 4) ≠ 3))]
    have value : dot2 (m-n) v = (hue (σ 0)+hue (σ 1)-(hue (σ 2)+hue (σ 3)))/8 := by linarith
    rw [value]
  rw [chosen]
  exact four_partition_levels hue σ

/-- If every axis participates in an actual four-hue cross rectangle between the same
    two distinct centers, there are at most six pairwise nonparallel axes of one length.
    Each participating axis may be based at either of the two centers. -/
theorem six_axes_of_four_cross_hues (k : ℕ) (m n : Point) (centers : m ≠ n)
    (v : Fin k → Point) (length : ∀ i j, normSq (v i) = normSq (v j))
    (distinct : ∀ i j, det2 (v i) (v j) = 0 → i = j) (hue : Fin 4 → ℝ)
    (mixed : ∀ i, ∃ w σ, FourCross m n (v i) w hue σ ∨ FourCross n m (v i) w hue σ) :
    k ≤ 6 := by
  apply six_axes_of_three_projections k (m-n) (sub_ne_zero.mpr centers) v length distinct
    (partitionLevel hue {0,1} {2,3}) (partitionLevel hue {0,2} {1,3}) (partitionLevel hue {0,3} {1,2})
  intro i
  obtain ⟨w,σ,h|h⟩ := mixed i
  · exact four_row_levels m n (v i) w hue σ h
  · have e := four_row_levels n m (v i) w hue σ h
    have sign : dot2 (n-m) (v i) = -dot2 (m-n) (v i) := by dsimp [dot2] <;> ring
    simpa only [sign,neg_sq] using e


def axisEnd (m v : Point) (upper : Bool) : Point := if upper then m+v else m-v

/-- Two disjoint diameters of the same planar set have nonparallel direction vectors. -/
theorem disjoint_diameter_directions (m n v w : Point) (length : normSq v = normSq w)
    (separate : m+v ≠ n+w ∧ m+v ≠ n-w)
    (cap : ∀ s t, squareDist (axisEnd m v s) (axisEnd n w t) ≤ 4*normSq v) :
    det2 v w ≠ 0 := by
  intro h
  rcases parallel_equal_norm length h with eq|eq
  · subst w
    have same := opposite_caps (m := m) (n := n) (v := v) (cap true false) (cap false true)
    exact separate.1 (congrArg (fun z : Point => z+v) same)
  · subst w
    have a := cap true true
    have b := cap false false
    change squareDist (m+v) (n+ -v) ≤ 4*normSq v at a
    change squareDist (m-v) (n- -v) ≤ 4*normSq v at b
    rw [add_neg_eq_sub] at a
    rw [sub_neg_eq_add] at b
    have same := opposite_caps a b
    exact separate.2 (by rw [same,sub_neg_eq_add])

/-- The nonparallel requirement in the four-hue bound follows when the endpoints form
    an injectively indexed physical diameter matching. -/
theorem six_disjoint_diameters_of_four_cross_hues (k : ℕ) (m n : Point) (centers : m ≠ n)
    (base v : Fin k → Point) (length : ∀ i j, normSq (v i) = normSq (v j))
    (endpoints : Function.Injective (fun p : Fin k × Bool => axisEnd (base p.1) (v p.1) p.2))
    (cap : ∀ i j s t, squareDist (axisEnd (base i) (v i) s) (axisEnd (base j) (v j) t)
      ≤ 4*normSq (v i)) (hue : Fin 4 → ℝ)
    (mixed : ∀ i, ∃ w σ, (base i = m ∧ FourCross m n (v i) w hue σ) ∨
      (base i = n ∧ FourCross n m (v i) w hue σ)) : k ≤ 6 := by
  refine six_axes_of_four_cross_hues k m n centers v length ?_ hue ?_
  · intro i j flat
    by_contra ne
    have sep (b : Bool) : axisEnd (base i) (v i) true ≠ axisEnd (base j) (v j) b := by
      intro h
      have eq : (i,true) = (j,b) := endpoints h
      exact ne (congrArg Prod.fst eq)
    exact disjoint_diameter_directions (base i) (base j) (v i) (v j) (length i j)
      ⟨sep true,sep false⟩ (cap i j) flat
  · intro i
    obtain ⟨w,σ,h|h⟩ := mixed i
    · exact ⟨w,σ,Or.inl h.2⟩
    · exact ⟨w,σ,Or.inr h.2⟩

#print axioms interior
#print axioms opposite_ordinates
#print axioms palette_turn
#print axioms no_three_oriented
#print axioms no_three_coordinate
#print axioms no_three_two_radius_diameters
#print axioms no_three_at_unit_pins
#print axioms no_three_at_diameter_pins
#print axioms common_midpoint_coordinates
#print axioms common_midpoint_of_opposite_cross_distances
#print axioms common_midpoint_of_diametral_cross_distances
#print axioms two_oriented_rigidity
#print axioms two_at_diameter_pins
#print axioms upper_spoke_injective
#print axioms native_chart
#print axioms oriented_indices
#print axioms diameter_spokes_injective
#print axioms diameter_matching_le_spoke_palette
#print axioms saturated_spoke_differences
#print axioms opposite_row_difference
#print axioms axes_le_twice_projection_levels
#print axioms six_axes_of_three_projections
#print axioms six_axes_of_four_cross_hues
#print axioms disjoint_diameter_directions
#print axioms six_disjoint_diameters_of_four_cross_hues

end Erdos132.TwoRadiusDiameterObservers
