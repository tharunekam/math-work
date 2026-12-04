import Mathlib

/-! Minimum-cost pruning and the exact two-column join for the 17×33 lower rectangle. -/
namespace CapDP.LowerTransfer

abbrev Layer (σ : Type) := Finset (σ × Nat)

/-- Every attained state and cost in `raw` has an equal state at no larger
attained cost in `kept`. -/
def Covers {σ : Type} (kept raw : Layer σ) : Prop :=
  ∀ p ∈ raw, ∃ q ∈ kept, q.1 = p.1 ∧ q.2 ≤ p.2

def minima {σ : Type} [DecidableEq σ] (f : Layer σ) : Layer σ :=
  f.filter fun p => (f.filter fun q => q.1 = p.1 ∧ q.2 < p.2) = ∅

theorem minima_subset {σ : Type} [DecidableEq σ] (f : Layer σ) : minima f ⊆ f := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1

theorem minima_cover {σ : Type} [DecidableEq σ] (f : Layer σ) : Covers (minima f) f := by
  rintro ⟨s,c⟩ hc
  classical
  let P : Nat → Prop := fun n => (s,n) ∈ f
  have ex : ∃ n, P n := ⟨c,hc⟩
  let n := Nat.find ex
  have hn : (s,n) ∈ f := Nat.find_spec ex
  have least (k : Nat) (hk : (s,k) ∈ f) : n ≤ k := Nat.find_min' ex hk
  refine ⟨(s,n), Finset.mem_filter.mpr ⟨hn, ?_⟩, rfl, least c hc⟩
  ext q
  constructor
  · intro hq
    obtain ⟨hqf, eq, lt⟩ := Finset.mem_filter.mp hq
    rcases q with ⟨t,v⟩
    change t = s at eq
    change v < n at lt
    subst t
    exact False.elim ((Nat.not_lt_of_ge (least v hqf)) lt)
  · intro hq
    exact False.elim (by simpa using hq)

theorem covers_trans {σ : Type} {a b c : Layer σ} (ab : Covers a b) (bc : Covers b c) :
    Covers a c := by
  intro p hp
  obtain ⟨q,hq,kq,vq⟩ := bc p hp
  obtain ⟨r,hr,kr,vr⟩ := ab q hq
  exact ⟨r,hr,kr.trans kq,vr.trans vq⟩

/-- A transition depends only on the current carry and fixed data for the
column. Its nonnegative cost is added to the holes already finalized. -/
def extend {σ : Type} [DecidableEq σ] (f : Layer σ) (edges : σ → Layer σ) : Layer σ :=
  f.biUnion fun p => (edges p.1).image fun e => (e.1,p.2+e.2)

theorem extend_covers {σ : Type} [DecidableEq σ] {f g : Layer σ} (h : Covers f g)
    (edges : σ → Layer σ) : Covers (extend f edges) (extend g edges) := by
  intro p hp
  obtain ⟨old, hold, hnext⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨edge, hedge, rfl⟩ := Finset.mem_image.mp hnext
  obtain ⟨q, hq, hkey, hcost⟩ := h old hold
  refine ⟨(edge.1,q.2+edge.2), ?_, rfl, Nat.add_le_add_right hcost _⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨q,hq,Finset.mem_image.mpr ⟨edge, ?_, rfl⟩⟩
  rw [hkey]
  exact hedge

theorem extend_subset {σ : Type} [DecidableEq σ] {f g : Layer σ} (sub : f ⊆ g)
    (edges : σ → Layer σ) : extend f edges ⊆ extend g edges := by
  intro p hp
  obtain ⟨old, ho, hnext⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨old, sub ho, hnext⟩

def run {σ : Type} [DecidableEq σ] (prune : Bool) :
    List (σ → Layer σ) → Layer σ → Layer σ
  | [], f => f
  | e :: es, f => run prune es (if prune then minima (extend f e) else extend f e)

theorem run_covers {σ : Type} [DecidableEq σ] (es : List (σ → Layer σ)) {f g : Layer σ}
    (h : Covers f g) : Covers (run true es f) (run false es g) := by
  induction es generalizing f g with
  | nil => exact h
  | cons e es ih =>
    exact ih (covers_trans (minima_cover _) (extend_covers h e))

theorem run_subset {σ : Type} [DecidableEq σ] (es : List (σ → Layer σ)) {f g : Layer σ}
    (sub : f ⊆ g) : run true es f ⊆ run false es g := by
  induction es generalizing f g with
  | nil => exact sub
  | cons e es ih =>
    apply ih
    intro p hp
    exact extend_subset sub e ((minima_subset _) hp)

/-- The budget cutoff also preserves every path ending within the budget,
since each future column charges a natural number of newly finalized holes. -/
theorem prior_cost_le_of_accepted {old extra budget : Nat} (h : old + extra ≤ budget) :
    old ≤ budget := by omega

abbrev Rows := Finset Nat

structure Seam where
  first : Rows
  second : Rows
  deriving DecidableEq

/-- The left state lists absolute columns (16,17). The right state lists
absolute columns (17,16). Both include the common fixed upper occupation. -/
def Joinable (base left right : Seam) : Prop :=
  left.first ∩ right.second = base.first ∧ left.second ∩ right.first = base.second

def ExtraFree (base left right : Seam) : Prop :=
  Disjoint (left.first \ base.first) (right.second \ base.first) ∧
  Disjoint (left.second \ base.second) (right.first \ base.second)

theorem overlap_iff_extra (base x y : Rows) (bx : base ⊆ x) (by' : base ⊆ y) :
    x ∩ y = base ↔ Disjoint (x \ base) (y \ base) := by
  constructor
  · intro eq
    apply Finset.disjoint_left.mpr
    intro p px py
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp px
    have hb : p ∈ x ∩ y := Finset.mem_inter.mpr ⟨hx,(Finset.mem_sdiff.mp py).1⟩
    rw [eq] at hb
    exact hn hb
  · intro h
    ext p
    constructor
    · intro hp
      by_contra outside
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hp
      exact Finset.disjoint_left.mp h (Finset.mem_sdiff.mpr ⟨hx,outside⟩)
        (Finset.mem_sdiff.mpr ⟨hy,outside⟩)
    · intro hp
      exact Finset.mem_inter.mpr ⟨bx hp,by' hp⟩

theorem joinable_iff_extra (base left right : Seam)
    (hl₁ : base.first ⊆ left.first) (hr₁ : base.first ⊆ right.second)
    (hl₂ : base.second ⊆ left.second) (hr₂ : base.second ⊆ right.first) :
    Joinable base left right ↔ ExtraFree base left right := by
  exact and_congr (overlap_iff_extra _ _ _ hl₁ hr₁) (overlap_iff_extra _ _ _ hl₂ hr₂)

def rowsAt (points : Finset (Nat × Nat)) (c : Nat) : Rows :=
  (points.filter (fun q => q.2 = c)).image Prod.fst

theorem mem_rowsAt (points : Finset (Nat × Nat)) (r c : Nat) :
    r ∈ rowsAt points c ↔ (r,c) ∈ points := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, hp, hi⟩ := Finset.mem_image.mp h
    obtain ⟨hit,hj⟩ := Finset.mem_filter.mp hp
    change i = r at hi
    change j = c at hj
    simpa only [hi,hj] using hit
  · intro h
    exact Finset.mem_image.mpr ⟨(r,c),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

/-- Absolute-coordinate criterion for disjoint left/right residual
footprints. Bounds follow from the partition of width-three boxes by anchor. -/
theorem disjoint_iff_seam (left right : Finset (Nat × Nat))
    (hl : ∀ p ∈ left, p.2 ≤ 17) (hr : ∀ p ∈ right, 16 ≤ p.2) :
    Disjoint left right ↔
      Disjoint (rowsAt left 16) (rowsAt right 16) ∧
      Disjoint (rowsAt left 17) (rowsAt right 17) := by
  constructor
  · intro h
    have each (c : Nat) : Disjoint (rowsAt left c) (rowsAt right c) := by
      apply Finset.disjoint_left.mpr
      intro r l q
      exact Finset.disjoint_left.mp h ((mem_rowsAt ..).mp l) ((mem_rowsAt ..).mp q)
    exact ⟨each 16,each 17⟩
  · rintro ⟨a,b⟩
    apply Finset.disjoint_left.mpr
    rintro ⟨r,c⟩ l q
    have l' : c ≤ 17 := hl _ l
    have q' : 16 ≤ c := hr _ q
    have hc : c = 16 ∨ c = 17 := by omega
    rcases hc with rfl | rfl
    · exact Finset.disjoint_left.mp a ((mem_rowsAt ..).mpr l) ((mem_rowsAt ..).mpr q)
    · exact Finset.disjoint_left.mp b ((mem_rowsAt ..).mpr l) ((mem_rowsAt ..).mpr q)

def newHoles (core : Rows) (left right : Seam) : Nat :=
  (core \ (left.first ∪ right.second)).card + (core \ (left.second ∪ right.first)).card

def joinedCost (core : Rows) (left right : Seam) (lcost rcost : Nat) : Nat :=
  lcost + rcost + newHoles core left right

theorem exact_hole_count (core : Rows) (left right : Seam)
    (ha : left.first ∪ right.second ⊆ core) (hb : left.second ∪ right.first ⊆ core) :
    newHoles core left right + (left.first ∪ right.second).card +
      (left.second ∪ right.first).card = 2 * core.card := by
  have a := Finset.card_sdiff_add_card_eq_card ha
  have b := Finset.card_sdiff_add_card_eq_card hb
  unfold newHoles
  omega

theorem seam_34 (left right : Seam)
    (ha : left.first ∪ right.second ⊆ Finset.range 17)
    (hb : left.second ∪ right.first ⊆ Finset.range 17) :
    newHoles (Finset.range 17) left right =
      34 - (left.first ∪ right.second).card - (left.second ∪ right.first).card := by
  have h := exact_hole_count _ _ _ ha hb
  simp only [Finset.card_range] at h
  omega

def score (base state : Seam) (cost : Nat) : Int :=
  (state.first.card : Int) + state.second.card - base.first.card - base.second.card - cost

/-- On collision-free pairs the score threshold is equivalent to the
physical hole budget. The arithmetic is over integers, including negative scores. -/
theorem score_iff_budget (base left right : Seam) (core : Rows) (lcost rcost budget : Nat)
    (hjoin : Joinable base left right)
    (ha : left.first ∪ right.second ⊆ core) (hb : left.second ∪ right.first ⊆ core) :
    joinedCost core left right lcost rcost ≤ budget ↔
      2 * (core.card : Int) - base.first.card - base.second.card - budget ≤
        score base left lcost + score base right rcost := by
  have h₁ := Finset.card_union_add_card_inter left.first right.second
  have h₂ := Finset.card_union_add_card_inter left.second right.first
  rw [hjoin.1] at h₁
  rw [hjoin.2] at h₂
  have holes := exact_hole_count _ _ _ ha hb
  unfold joinedCost score
  omega

def Accepts (core : Rows) (base : Seam) (budget : Nat) (left right : Layer Seam) : Prop :=
  ∃ l ∈ left, ∃ r ∈ right, Joinable base l.1 r.1 ∧ joinedCost core l.1 r.1 l.2 r.2 ≤ budget

theorem accepts_of_covers {core : Rows} {base : Seam} {budget : Nat}
    {lRaw rRaw lKept rKept : Layer Seam}
    (hl : Covers lKept lRaw) (hr : Covers rKept rRaw)
    (h : Accepts core base budget lRaw rRaw) : Accepts core base budget lKept rKept := by
  obtain ⟨l,lm,r,rm,compat,cost⟩ := h
  obtain ⟨u,lu,ul,cu⟩ := hl l lm
  obtain ⟨v,rv,vr,cv⟩ := hr r rm
  refine ⟨u,lu,v,rv,?_,?_⟩
  · simpa only [ul,vr] using compat
  · rw [ul,vr]
    unfold joinedCost at cost ⊢
    omega

theorem accepts_minima_iff (core : Rows) (base : Seam) (budget : Nat) (left right : Layer Seam) :
    Accepts core base budget (minima left) (minima right) ↔ Accepts core base budget left right := by
  constructor
  · rintro ⟨l,hl,r,hr,hj,hc⟩
    exact ⟨l,minima_subset _ hl,r,minima_subset _ hr,hj,hc⟩
  · exact accepts_of_covers (minima_cover _) (minima_cover _)

theorem accepts_run_iff (core : Rows) (base : Seam) (budget : Nat) (left right : Layer Seam)
    (leftSteps rightSteps : List (Seam → Layer Seam)) :
    Accepts core base budget (run true leftSteps left) (run true rightSteps right) ↔
      Accepts core base budget (run false leftSteps left) (run false rightSteps right) := by
  constructor
  · rintro ⟨l,hl,r,hr,hj,hc⟩
    exact ⟨l, run_subset leftSteps (show left ⊆ left from fun ⦃_⦄ h => h) hl,
      r, run_subset rightSteps (show right ⊆ right from fun ⦃_⦄ h => h) hr, hj, hc⟩
  · apply accepts_of_covers
    · exact run_covers leftSteps (fun p h => ⟨p,h,rfl,le_rfl⟩)
    · exact run_covers rightSteps (fun p h => ⟨p,h,rfl,le_rfl⟩)

def within {σ : Type} (cap : Nat) (f : Layer σ) : Layer σ :=
  f.filter fun p => p.2 ≤ cap

theorem empty_capped_floor {σ : Type} {cap : Nat} {f : Layer σ} (h : within cap f = ∅) :
    ∀ p ∈ f, cap+1 ≤ p.2 := by
  intro p hp
  by_contra! low
  have mem : p ∈ within cap f := Finset.mem_filter.mpr ⟨hp, by omega⟩
  rw [h] at mem
  simpa using mem

theorem independent_floors_exclude {core : Rows} {base : Seam} {budget a b : Nat}
    {left right : Layer Seam}
    (hl : ∀ p ∈ left, a ≤ p.2) (hr : ∀ p ∈ right, b ≤ p.2) (tooMany : budget < a+b) :
    ¬ Accepts core base budget left right := by
  rintro ⟨l,lm,r,rm,_,cost⟩
  have lfloor := hl l lm
  have rfloor := hr r rm
  unfold joinedCost at cost
  omega

theorem restrict_by_opposite_floors {core : Rows} {base : Seam} {budget a b : Nat}
    {left right : Layer Seam} (hl : ∀ p ∈ left, a ≤ p.2) (hr : ∀ p ∈ right, b ≤ p.2) :
    Accepts core base budget (within (budget-b) left) (within (budget-a) right) ↔
      Accepts core base budget left right := by
  constructor
  · rintro ⟨l,lm,r,rm,hj,hc⟩
    exact ⟨l,(Finset.mem_filter.mp lm).1,r,(Finset.mem_filter.mp rm).1,hj,hc⟩
  · rintro ⟨l,lm,r,rm,hj,hc⟩
    have lfloor := hl l lm
    have rfloor := hr r rm
    refine ⟨l,Finset.mem_filter.mpr ⟨lm, ?_⟩,r,Finset.mem_filter.mpr ⟨rm, ?_⟩,hj,hc⟩
    all_goals
      unfold joinedCost at hc
      omega

end CapDP.LowerTransfer
