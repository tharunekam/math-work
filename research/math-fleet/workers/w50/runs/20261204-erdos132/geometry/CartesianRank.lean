import OMAReductions.R_erdos_132_R2

namespace Erdos132.CartesianRank

open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def lengths (A : Finset Plane) :=
  A.offDiag.image (fun e => dist e.1 e.2)

private theorem distance_squared (x y : Plane) :
    dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- The order used to scan a row or column. Each of these coordinate choices
preserves squared Euclidean distances. -/
inductive Direction | left | right | below

private noncomputable def along (dir : Direction) (p : Plane) : ℝ :=
  match dir with
  | .left => p 0
  | .right => -(p 0)
  | .below => p 1

private noncomputable def across (dir : Direction) (p : Plane) : ℝ :=
  match dir with
  | .left | .right => p 1
  | .below => p 0

private theorem squared_in_axes (dir : Direction) (p q : Plane) :
    dist p q ^ 2 = (along dir p-along dir q)^2+(across dir p-across dir q)^2 := by
  rw [distance_squared]
  cases dir <;> simp only [along,across] <;> ring

private theorem axes_ext (dir : Direction) {p q : Plane}
    (h : along dir p = along dir q) (k : across dir p = across dir q) : p=q := by
  have zero : dist p q ^ 2 = 0 := by simp [squared_in_axes dir p q,h,k]
  rcases mul_eq_zero.mp (by simpa only [pow_two] using zero) with h | h <;> exact dist_eq_zero.mp h

private noncomputable def leftRow (dir : Direction) (A : Finset Plane) (p : Plane) :=
  A.filter (fun x => across dir x = across dir p ∧ along dir x < along dir p)

/-- Moving left along a row strictly increases distance to every fixed site
whose first coordinate is at least that of the starting point. -/
theorem farther_to_left (dir : Direction) {x p q : Plane} (same : across dir x = across dir p)
    (left : along dir x < along dir p) (right : along dir p ≤ along dir q) : dist p q < dist x q := by
  have prod : 0 < (along dir p-along dir x)*(2*along dir q-along dir x-along dir p) := mul_pos (by linarith) (by linarith)
  have hs : dist p q ^ 2 < dist x q ^ 2 := by
    rw [squared_in_axes dir, squared_in_axes dir, same]
    nlinarith only [prod]
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (show 0 ≤ dist p q from dist_nonneg)
    (show 0 ≤ dist x q from dist_nonneg))
  nlinarith only [hmul,hs]

/-- An upper-rank bound controls the number of occupied sites to the left
of either endpoint oriented toward increasing horizontal coordinate. -/
theorem row_card_le_upper_rank (dir : Direction) {A : Finset Plane} {p q : Plane}
    (hq : q ∈ A) (orient : along dir p ≤ along dir q) :
    (leftRow dir A p).card ≤ ((lengths A).filter (dist p q < ·)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x : Plane => dist x q)
  · intro x hx
    obtain ⟨hxA,hrow,hleft⟩ := Finset.mem_filter.mp hx
    have ne : x ≠ q := by
      intro eq
      rw [eq] at hleft
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,q),
      Finset.mem_offDiag.mpr ⟨hxA,hq,ne⟩,rfl⟩,farther_to_left dir hrow hleft orient⟩
  · intro x hx y hy eq
    obtain ⟨_,hxr,hxl⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hyr,hyl⟩ := Finset.mem_filter.mp hy
    have rows := hxr.trans hyr.symm
    have col : along dir x = along dir y := by
      rcases lt_trichotomy (along dir x) (along dir y) with less | same | more
      · have h := farther_to_left dir rows less (hyl.le.trans orient)
        exact False.elim ((ne_of_gt h) eq)
      · exact same
      · have h := farther_to_left dir rows.symm more (hxl.le.trans orient)
        exact False.elim ((ne_of_lt h) eq)
    exact axes_ext dir col rows

private theorem span_square (a b : ℝ) : (max a b-min a b)^2=(a-b)^2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]

private theorem recover_oriented_pair {a b u v : ℝ}
    (orientation : decide (a≤b) = decide (u≤v)) (low : min a b = min u v)
    (squares : (a-b)^2=(u-v)^2) : a=u ∧ b=v := by
  have product : ((a-b)-(u-v))*((a-b)+(u-v))=0 := by nlinarith only [squares]
  by_cases h : a≤b
  · have t : u≤v := by
      by_contra nt
      simp [h,nt] at orientation
    rw [min_eq_left h, min_eq_left t] at low
    rcases mul_eq_zero.mp product with z | z <;> constructor <;> linarith
  · have t : ¬u≤v := by
      intro ht
      simp [h,ht] at orientation
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge t)] at low
    rcases mul_eq_zero.mp product with z | z <;> constructor <;> linarith

private abbrev BoxCode := (Bool × Bool) × ((ℝ × ℝ) × ℝ)

private noncomputable def boxCode (e : Plane × Plane) : BoxCode :=
  ((decide (e.1 0 ≤ e.2 0),decide (e.1 1 ≤ e.2 1)),
    ((min (e.1 0) (e.2 0), max (e.1 0) (e.2 0)), min (e.1 1) (e.2 1)))

private theorem box_injective_at_distance {p q u v : Plane}
    (ed : dist p q = dist u v) (hc : boxCode (p,q) = boxCode (u,v)) : (p,q)=(u,v) := by
  have oc : decide (p 0 ≤ q 0) = decide (u 0 ≤ v 0) := congrArg (fun z : BoxCode => z.1.1) hc
  have orow : decide (p 1 ≤ q 1) = decide (u 1 ≤ v 1) := congrArg (fun z : BoxCode => z.1.2) hc
  have lo : min (p 0) (q 0) = min (u 0) (v 0) := congrArg (fun z : BoxCode => z.2.1.1) hc
  have hi : max (p 0) (q 0) = max (u 0) (v 0) := congrArg (fun z : BoxCode => z.2.1.2) hc
  have lr : min (p 1) (q 1) = min (u 1) (v 1) := congrArg (fun z : BoxCode => z.2.2) hc
  have xs : (p 0-q 0)^2=(u 0-v 0)^2 := by
    calc
      _ = (max (p 0) (q 0)-min (p 0) (q 0))^2 := (span_square _ _).symm
      _ = (max (u 0) (v 0)-min (u 0) (v 0))^2 := by rw [lo,hi]
      _ = _ := span_square _ _
  have ds : dist p q ^ 2 = dist u v ^ 2 := congrArg (fun x : ℝ => x^2) ed
  rw [distance_squared,distance_squared] at ds
  have ys : (p 1-q 1)^2=(u 1-v 1)^2 := by linarith only [xs,ds]
  obtain ⟨x₁,x₂⟩ := recover_oriented_pair oc lo xs
  obtain ⟨y₁,y₂⟩ := recover_oriented_pair orow lr ys
  apply Prod.ext
  · ext i
    fin_cases i <;> assumption
  · ext i
    fin_cases i <;> assumption

/-- A fixed Euclidean length determines the missing fourth bounding-box
coordinate from any three, with at most two unordered diagonals. -/
theorem multiplicity_of_coordinate_cover (A : Finset Plane) (d : ℝ)
    (L R B : Finset ℝ) (covered : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = d →
      min (p 0) (q 0) ∈ L ∧ max (p 0) (q 0) ∈ R ∧ min (p 1) (q 1) ∈ B) :
    OMA.S_erdos_132.pairMultiplicity A d ≤ 2*((L.card*R.card)*B.card) := by
  classical
  let E := A.offDiag.filter (fun e => dist e.1 e.2 = d)
  let T := (Finset.univ : Finset (Bool × Bool)) ×ˢ ((L ×ˢ R) ×ˢ B)
  have maps : Set.MapsTo boxCode (↑E : Set (Plane × Plane)) (↑T : Set BoxCode) := by
    rintro ⟨p,q⟩ he
    obtain ⟨hpq,hd⟩ := Finset.mem_filter.mp he
    obtain ⟨hp,hq,hn⟩ := Finset.mem_offDiag.mp hpq
    obtain ⟨hl,hr,hb⟩ := covered p hp q hq hn hd
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hl,hr⟩,hb⟩⟩
  have inject : Set.InjOn boxCode (↑E : Set (Plane × Plane)) := by
    rintro ⟨p,q⟩ h₁ ⟨u,v⟩ h₂ hc
    exact box_injective_at_distance ((Finset.mem_filter.mp h₁).2.trans
      (Finset.mem_filter.mp h₂).2.symm) hc
  have hc := Finset.card_le_card_of_injOn boxCode maps inject
  have count : T.card = 4*((L.card*R.card)*B.card) := by simp [T,Finset.card_product]
  rw [count] at hc
  change E.card / 2 ≤ 2*((L.card*R.card)*B.card)
  omega

private noncomputable def levels (dir : Direction) (A : Finset Plane) :=
  A.image (along dir)

private noncomputable def rowLevels (dir : Direction) (A : Finset Plane) (p : Plane) :=
  (A.filter (fun x => across dir x = across dir p)).image (along dir)

/-- Number of coordinate values missing from the selected row or column. -/
noncomputable def vacancies (dir : Direction) (A : Finset Plane) (p : Plane) : ℕ :=
  (levels dir A \ rowLevels dir A p).card

private noncomputable def prefix (X : Finset ℝ) (k : ℕ) :=
  X.filter (fun x => (X.filter (· < x)).card < k)

private theorem prefix_card (X : Finset ℝ) (k : ℕ) : (prefix X k).card ≤ k := by
  classical
  let idx := fun x : ℝ => (X.filter (· < x)).card
  have strict {x y : ℝ} (hx : x ∈ X) (lt : x<y) : idx x < idx y := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro z hz
      obtain ⟨hzX,hzx⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzX,hzx.trans lt⟩
    · intro eq
      have hy : x ∈ X.filter (· < y) := Finset.mem_filter.mpr ⟨hx,lt⟩
      rw [← eq] at hy
      exact (lt_irrefl x) (Finset.mem_filter.mp hy).2
  calc
    (prefix X k).card ≤ (Finset.range k).card := by
      apply Finset.card_le_card_of_injOn idx
      · intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x hx y hy eq
        rcases lt_trichotomy x y with h | h | h
        · exact False.elim ((ne_of_lt (strict (Finset.mem_filter.mp hx).1 h)) eq)
        · exact h
        · exact False.elim ((ne_of_gt (strict (Finset.mem_filter.mp hy).1 h)) eq)
    _ = k := Finset.card_range _

private theorem lower_level_count (dir : Direction) (A : Finset Plane) (p : Plane) :
    ((levels dir A).filter (· < along dir p)).card ≤
      (leftRow dir A p).card + vacancies dir A p := by
  classical
  let X := levels dir A
  let U := (leftRow dir A p).image (along dir)
  let V := X \ rowLevels dir A p
  have sub : X.filter (· < along dir p) ⊆ U ∪ V := by
    intro z hz
    obtain ⟨hzX,hlt⟩ := Finset.mem_filter.mp hz
    by_cases hr : z ∈ rowLevels dir A p
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hxA,hac⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,
        Finset.mem_filter.mpr ⟨hxA,hac,hlt⟩,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzX,hr⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _))

private theorem min_in_prefix (dir : Direction) {A : Finset Plane} {h j : ℕ} {d : ℝ}
    (gap : ∀ x ∈ A, vacancies dir A x ≤ h)
    (rank : ((lengths A).filter (d < ·)).card ≤ j)
    {p q : Plane} (hp : p ∈ A) (hq : q ∈ A) (ed : dist p q = d) :
    min (along dir p) (along dir q) ∈ prefix (levels dir A) (j+h+1) := by
  classical
  have atEnd {x y : Plane} (hx : x ∈ A) (hy : y ∈ A)
      (orient : along dir x ≤ along dir y) (dist_eq : dist x y = d) :
      along dir x ∈ prefix (levels dir A) (j+h+1) := by
    have hr := row_card_le_upper_rank dir hy orient
    rw [dist_eq] at hr
    have hl := (lower_level_count dir A x).trans (Nat.add_le_add (hr.trans rank) (gap x hx))
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,by omega⟩
  rcases le_total (along dir p) (along dir q) with hn | hn
  · rw [min_eq_left hn]
    exact atEnd hp hq hn ed
  · rw [min_eq_right hn]
    exact atEnd hq hp hn ((dist_comm q p).trans ed)

/-- In a near-complete orthogonal grid, every distance in a fixed upper rank
has bounded multiplicity, independently of the cardinality of the grid. -/
theorem multiplicity_le_of_vacancies (A : Finset Plane) (d : ℝ) {j h : ℕ}
    (gap : ∀ dir : Direction, ∀ x ∈ A, vacancies dir A x ≤ h)
    (rank : ((lengths A).filter (d < ·)).card ≤ j) :
    OMA.S_erdos_132.pairMultiplicity A d ≤ 2*(j+h+1)^3 := by
  classical
  let K := j+h+1
  let L := prefix (levels .left A) K
  let U := prefix (levels .right A) K
  let R := U.image (fun t : ℝ => -t)
  let B := prefix (levels .below A) K
  have cov : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = d →
      min (p 0) (q 0) ∈ L ∧ max (p 0) (q 0) ∈ R ∧ min (p 1) (q 1) ∈ B := by
    intro p hp q hq _ ed
    refine ⟨min_in_prefix .left (gap .left) rank hp hq ed,?_,
      min_in_prefix .below (gap .below) rank hp hq ed⟩
    have hu : min (-(p 0)) (-(q 0)) ∈ U := min_in_prefix .right (gap .right) rank hp hq ed
    refine Finset.mem_image.mpr ⟨_,hu,?_⟩
    rcases le_total (p 0) (q 0) with ho | ho
    · rw [max_eq_right ho,min_eq_right (neg_le_neg ho),neg_neg]
    · rw [max_eq_left ho,min_eq_left (neg_le_neg ho),neg_neg]
  have hl : L.card ≤ K := prefix_card _ _
  have hr : R.card ≤ K := Finset.card_image_le.trans (prefix_card _ _)
  have hb : B.card ≤ K := prefix_card _ _
  calc
    _ ≤ 2*((L.card*R.card)*B.card) := multiplicity_of_coordinate_cover A d L R B cov
    _ ≤ 2*((K*K)*K) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul hl hr) hb)
    _ = 2*(j+h+1)^3 := by dsimp [K]; ring

/-- The upper ranks in an incomplete grid provide k actual rare lengths
whenever the rank and vacancy bounds fit inside the size of the set. -/
theorem k_rare_of_vacancies (A : Finset Plane) {h k : ℕ}
    (gap : ∀ dir : Direction, ∀ x ∈ A, vacancies dir A x ≤ h)
    (realized : k ≤ (lengths A).card)
    (size : 2*(k+h)^3 ≤ A.card) : k ≤ (OMA.S_erdos_132.rareDistances A).card := by
  classical
  let top := (lengths A).filter (fun d => ((lengths A).filter (d < ·)).card < k)
  have hcard : top.card = k := OMA.R_erdos_132_R2.topK_card _ realized
  have sub : top ⊆ OMA.S_erdos_132.rareDistances A := by
    intro d hd
    obtain ⟨hdA,hr⟩ := Finset.mem_filter.mp hd
    let j := ((lengths A).filter (d < ·)).card
    have jlt : j < k := hr
    have actual := multiplicity_le_of_vacancies A d (j := j) gap (Nat.le_refl _)
    refine Finset.mem_filter.mpr ⟨hdA,OMA.R_erdos_132_R2.multiplicity_pos hdA,?_⟩
    exact actual.trans ((show 2*(j+h+1)^3 ≤ 2*(k+h)^3 by gcongr <;> omega).trans size)
  rw [← hcard]
  exact Finset.card_le_card sub

/-- Explicit threshold uniform over clouds with a fixed bound on the number
of missing coordinate values on each occupied row and column. -/
theorem bounded_vacancies_diverge (h k : ℕ) :
    ∃ N : ℕ, ∀ A : Finset Plane, N ≤ A.card →
      (∀ dir : Direction, ∀ x ∈ A, vacancies dir A x ≤ h) →
      k ≤ (OMA.S_erdos_132.rareDistances A).card := by
  refine ⟨max (2*k^2+3) (2*(k+h)^3),?_⟩
  intro A hn gap
  have h₁ := (le_max_left (2*k^2+3) (2*(k+h)^3)).trans hn
  have h₂ := (le_max_right (2*k^2+3) (2*(k+h)^3)).trans hn
  refine k_rare_of_vacancies A gap ?_ h₂
  let s := (lengths A).card
  change k ≤ s
  by_contra! hs
  have nle : A.card-2 ≤ 2*s^2 :=
    OMA.R_erdos_132_R2.card_sub_two_le_two_mul_sq A (by omega)
  have sq : s^2 ≤ k^2 := by gcongr <;> omega
  omega

/-- Counting any strictly advancing path by upper rank. -/
theorem rank_budget_of_moves {α : Type*} (D : Finset ℝ) (valid : α → Prop)
    (value : α → ℝ) (budget : α → ℕ)
    (step : ∀ t, valid t → 0 < budget t →
      ∃ u, valid u ∧ budget t = budget u+1 ∧ value t < value u ∧ value u ∈ D) :
    ∀ t, valid t → budget t ≤ (D.filter (value t < ·)).card := by
  classical
  have ranked {r s : ℝ} (hs : s ∈ D) (hlt : r<s) :
      (D.filter (s < ·)).card < (D.filter (r < ·)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro z hz
      obtain ⟨hzD,hsz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzD,hlt.trans hsz⟩
    · intro eq
      have mem : s ∈ D.filter (r < ·) := Finset.mem_filter.mpr ⟨hs,hlt⟩
      rw [← eq] at mem
      exact (lt_irrefl s) (Finset.mem_filter.mp mem).2
  have aux : ∀ k : ℕ, ∀ t, budget t=k → valid t → k ≤ (D.filter (value t < ·)).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t ht vt
      by_cases pos : 0<k
      · obtain ⟨u,vu,decrease,advance,inside⟩ := step t vt (by omega)
        have prev := ih (budget u) (by omega) u rfl vu
        have inc := ranked inside advance
        omega
      · omega
  exact fun t vt => aux (budget t) t rfl vt

/-- Numbers of unused coordinate levels at the left, right, bottom and top. -/
structure Deficits where
  left : ℕ
  right : ℕ
  bottom : ℕ
  top : ℕ

namespace Deficits

def valid (m n : ℕ) (t : Deficits) := t.left+t.right≤m ∧ t.bottom+t.top≤n
def total (t : Deficits) := t.left+t.right+t.bottom+t.top
noncomputable def sqLength (X Y : ℕ → ℝ) (m n : ℕ) (t : Deficits) :=
  (X (m-t.right)-X t.left)^2+(Y (n-t.top)-Y t.bottom)^2

private theorem sq_increases {a b : ℝ} (ha : 0≤a) (hlt : a<b) : a^2 < b^2 := by
  have h := mul_pos (show 0 < b-a by linarith) (show 0 < b+a by linarith)
  nlinarith only [h]

/-- Every unused outer coordinate level in a complete product contributes
one strictly larger distance along a single monotone path. -/
theorem complete_product_rank (X Y : ℕ → ℝ) (m n : ℕ) (hx : StrictMono X) (hy : StrictMono Y)
    (D : Finset ℝ) (present : ∀ t, valid m n t → 0<sqLength X Y m n t → sqLength X Y m n t ∈ D)
    (t : Deficits) (ht : valid m n t) :
    total t ≤ (D.filter (sqLength X Y m n t < ·)).card := by
  refine rank_budget_of_moves D (valid m n) (sqLength X Y m n) total ?_ t ht
  intro z vz positive
  rcases z with ⟨a,b,c,e⟩
  change a+b≤m ∧ c+e≤n at vz
  change 0<a+b+c+e at positive
  have xorder := hx.monotone (show a ≤ m-b by omega)
  have yorder := hy.monotone (show c ≤ n-e by omega)
  have nonneg (u : Deficits) : 0 ≤ sqLength X Y m n u := by
    dsimp [sqLength]
    positivity
  have moved (u : Deficits) (vu : valid m n u) (one : total ⟨a,b,c,e⟩=total u+1)
      (adv : sqLength X Y m n ⟨a,b,c,e⟩ < sqLength X Y m n u) :
      ∃ v, valid m n v ∧ total ⟨a,b,c,e⟩=total v+1 ∧
        sqLength X Y m n ⟨a,b,c,e⟩ < sqLength X Y m n v ∧ sqLength X Y m n v ∈ D :=
    ⟨u,vu,one,adv,present u vu (lt_of_le_of_lt (nonneg _) adv)⟩
  by_cases ha : 0<a
  · apply moved ⟨a-1,b,c,e⟩ (by dsimp [valid]; omega) (by dsimp [total]; omega)
    have less := hx (show a-1<a by omega)
    have inc := sq_increases (sub_nonneg.mpr xorder) (show X (m-b)-X a < X (m-b)-X (a-1) by linarith)
    dsimp [sqLength]
    linarith only [inc]
  by_cases hb : 0<b
  · apply moved ⟨a,b-1,c,e⟩ (by dsimp [valid]; omega) (by dsimp [total]; omega)
    have less := hx (show m-b < m-(b-1) by omega)
    have inc := sq_increases (sub_nonneg.mpr xorder) (show X (m-b)-X a < X (m-(b-1))-X a by linarith)
    dsimp [sqLength]
    linarith only [inc]
  by_cases hc : 0<c
  · apply moved ⟨a,b,c-1,e⟩ (by dsimp [valid]; omega) (by dsimp [total]; omega)
    have less := hy (show c-1<c by omega)
    have inc := sq_increases (sub_nonneg.mpr yorder) (show Y (n-e)-Y c < Y (n-e)-Y (c-1) by linarith)
    dsimp [sqLength]
    linarith only [inc]
  have he : 0<e := by omega
  apply moved ⟨a,b,c,e-1⟩ (by dsimp [valid]; omega) (by dsimp [total]; omega)
  have less := hy (show n-e < n-(e-1) by omega)
  have inc := sq_increases (sub_nonneg.mpr yorder) (show Y (n-e)-Y c < Y (n-(e-1))-Y c by linarith)
  dsimp [sqLength]
  linarith only [inc]

end Deficits

/-- Point with prescribed orthogonal coordinates. -/
noncomputable def gridPoint (x y : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i=0 then x else y)

@[simp] private theorem gridPoint_zero (x y : ℝ) : gridPoint x y 0=x := rfl
@[simp] private theorem gridPoint_one (x y : ℝ) : gridPoint x y 1=y := rfl

private theorem grid_distance_square (X Y : ℕ → ℝ) (m n : ℕ) (t : Deficits) :
    dist (gridPoint (X t.left) (Y t.bottom)) (gridPoint (X (m-t.right)) (Y (n-t.top))) ^ 2
      = Deficits.sqLength X Y m n t := by
  rw [distance_squared]
  simp only [gridPoint_zero,gridPoint_one,Deficits.sqLength]
  ring

/-- An actual rectangular subgrid of A supplies the entire four-direction
rank lower bound in the original Euclidean distance spectrum of A. -/
theorem ambient_complete_product_rank (A : Finset Plane) (X Y : ℕ → ℝ) (m n : ℕ)
    (hx : StrictMono X) (hy : StrictMono Y)
    (cover : ∀ i ≤ m, ∀ v ≤ n, gridPoint (X i) (Y v) ∈ A)
    (t : Deficits) (ht : Deficits.valid m n t) :
    t.total ≤ ((lengths A).filter (fun d =>
      dist (gridPoint (X t.left) (Y t.bottom)) (gridPoint (X (m-t.right)) (Y (n-t.top))) < d)).card := by
  classical
  let D := (lengths A).image (fun s : ℝ => s^2)
  have realize : ∀ u, Deficits.valid m n u → 0 < Deficits.sqLength X Y m n u →
      Deficits.sqLength X Y m n u ∈ D := by
    intro u vu pos
    have left_le : u.left ≤ m := by have h := vu.1; omega
    have bottom_le : u.bottom ≤ n := by have h := vu.2; omega
    let p := gridPoint (X u.left) (Y u.bottom)
    let q := gridPoint (X (m-u.right)) (Y (n-u.top))
    have hphys : dist p q ^ 2 = Deficits.sqLength X Y m n u := grid_distance_square _ _ _ _ _
    have hp : p ∈ A := cover _ left_le _ bottom_le
    have hq : q ∈ A := cover _ (Nat.sub_le _ _) _ (Nat.sub_le _ _)
    have ne : p ≠ q := by
      intro eq
      rw [eq,dist_self] at hphys
      norm_num at hphys
      linarith
    exact Finset.mem_image.mpr ⟨dist p q, Finset.mem_image.mpr
      ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,ne⟩,rfl⟩,hphys⟩
  let d := dist (gridPoint (X t.left) (Y t.bottom)) (gridPoint (X (m-t.right)) (Y (n-t.top)))
  have deq : d^2 = Deficits.sqLength X Y m n t := grid_distance_square _ _ _ _ _
  have nonneg : 0 ≤ d := dist_nonneg
  have incl : D.filter (Deficits.sqLength X Y m n t < ·) ⊆
      ((lengths A).filter (d < ·)).image (fun s : ℝ => s^2) := by
    intro z hz
    obtain ⟨hzD,greater⟩ := Finset.mem_filter.mp hz
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hzD
    have sn : 0 ≤ s := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hs
      exact dist_nonneg
    have ord : d<s := by
      by_contra! le
      have prod := mul_nonneg (sub_nonneg.mpr le) (add_nonneg nonneg sn)
      nlinarith only [prod,greater,deq]
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,ord⟩,rfl⟩
  exact (Deficits.complete_product_rank X Y m n hx hy D realize t ht).trans
    ((Finset.card_le_card incl).trans Finset.card_image_le)

end Erdos132.CartesianRank
