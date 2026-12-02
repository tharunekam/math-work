import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Erase
import Mathlib.Tactic.Linarith

/-! Real-coordinate geometry for the finite OEIS A350417 square packing problem.
Integer column heights describe the already constructed terrain. Future squares
have arbitrary real coordinates, integer side lengths, and disjoint interiors.
Half-open rectangles assign each boundary point to the piece above or to its
right. Occupancy up to the target gives a necessary completion condition even
if irrelevant pieces above the target are unsupported. -/
namespace A350417

abbrev Skyline := Nat → Nat
abbrev Positions := Nat → ℝ × ℝ

def spans (p : Positions) (s : Nat) (x : ℝ) : Prop :=
  (p s).1 ≤ x ∧ x < (p s).1 + s

def occupies (p : Positions) (s : Nat) (x y : ℝ) : Prop :=
  spans p s x ∧ (p s).2 ≤ y ∧ y < (p s).2 + s

def column (i : Nat) (x : ℝ) : Prop :=
  (i : ℝ) ≤ x ∧ x < (i : ℝ) + 1

structure Packing (n T : Nat) (h : Skyline) (available tiles : Finset Nat)
    (p : Positions) : Prop where
  inventory : tiles ⊆ available
  bounds : ∀ s ∈ tiles, 0 < s ∧ 0 ≤ (p s).1 ∧ (p s).1 + s ≤ n
  above : ∀ s ∈ tiles, ∀ i < n, ∀ x, column i x → spans p s x → (h i : ℝ) ≤ (p s).2
  disjoint : ∀ s ∈ tiles, ∀ t ∈ tiles, s ≠ t → ∀ x y,
    occupies p s x y → ¬ occupies p t x y
  filled : ∀ i < n, ∀ x, column i x → ∀ y, (h i : ℝ) ≤ y → y < T →
    ∃ s ∈ tiles, occupies p s x y

def Completable (n T : Nat) (h : Skyline) (available : Finset Nat) : Prop :=
  ∃ tiles p, Packing n T h available tiles p

/-- One square of each integer size from 1 through n. -/
def stock (n : Nat) : Finset Nat := (Finset.range (n+1)).erase 0

/-- Every point directly beneath any square and above the floor is occupied. -/
def NoVoids (tiles : Finset Nat) (p : Positions) : Prop :=
  ∀ s ∈ tiles, ∀ x, spans p s x → ∀ y, 0 ≤ y → y < (p s).2 →
    ∃ t ∈ tiles, occupies p t x y

/-- A source-legal packing attaining T completely filled rows. -/
def Achievable (n T : Nat) : Prop :=
  ∃ tiles p, Packing n T (fun _ => 0) (stock n) tiles p ∧ NoVoids tiles p

theorem achievable_completable {n T : Nat} (h : Achievable n T) :
    Completable n T (fun _ => 0) (stock n) := by
  obtain ⟨tiles, p, hp, _⟩ := h
  exact ⟨tiles, p, hp⟩

def raised (h : Skyline) (a s i : Nat) : Nat :=
  if a ≤ i ∧ i < a + s then h i + s else h i

structure Valley (n T : Nat) (h : Skyline) (a b : Nat) : Prop where
  nonempty : a < b
  right : b ≤ n
  low : h a < T
  flat : ∀ i, a ≤ i → i < b → h i = h a
  leftWall : 0 < a → h a < h (a-1)
  rightWall : b < n → h a < h b

private theorem start_column (i : Nat) : column i i := by
  simp [column]

/-- In a completable local valley, the square covering the lower left corner
can be placed immediately on the current terrain. Its horizontal and vertical
coordinates are forced, even for completions supplied with real coordinates. -/
theorem extract_valley {n T a b : Nat} {h : Skyline} {available : Finset Nat}
    (v : Valley n T h a b) (hc : Completable n T h available) :
    ∃ s ∈ available, 0 < s ∧ a + s ≤ b ∧
      Completable n T (raised h a s) (available.erase s) := by
  rcases hc with ⟨tiles, p, P⟩
  have ha : a < n := lt_of_lt_of_le v.nonempty v.right
  obtain ⟨s, hs, covers⟩ := P.filled a ha a (start_column a) (h a) le_rfl (by exact_mod_cast v.low)
  obtain ⟨hspan, hbase, htop⟩ := covers
  have py : (p s).2 = h a := le_antisymm hbase (P.above s hs a ha a (start_column a) hspan)
  obtain ⟨hpos, hleft, _⟩ := P.bounds s hs
  have px : (p s).1 = a := by
    apply le_antisymm hspan.1
    by_contra! hshort
    have ha0 : 0 < a := by
      by_contra! hzero
      have : a = 0 := by omega
      simp [this] at hshort
      linarith
    have hpred : ((a-1:Nat) : ℝ) + 1 = a := by
      exact_mod_cast Nat.sub_add_cancel ha0
    let x : ℝ := max (p s).1 (a-1:Nat)
    have hxa : x < a := max_lt hshort (by linarith)
    have hxcol : column (a-1) x := ⟨le_max_right _ _, by linarith⟩
    have hxs : spans p s x := ⟨le_max_left _ _, lt_trans hxa hspan.2⟩
    have hp := P.above s hs (a-1) (by omega) x hxcol hxs
    rw [py] at hp
    exact (not_le_of_gt (v.leftWall ha0)) (by exact_mod_cast hp)
  have ends : a + s ≤ b := by
    by_contra! hb
    have sb := (P.bounds s hs).2.2
    rw [px] at sb
    have hn : a + s ≤ n := by exact_mod_cast sb
    have hbn : b < n := by omega
    have hbs : spans p s b := by
      rw [spans, px]
      constructor
      · exact_mod_cast v.nonempty.le
      · exact_mod_cast hb
    have hp := P.above s hs b hbn b (start_column b) hbs
    rw [py] at hp
    exact (not_le_of_gt (v.rightWall hbn)) (by exact_mod_cast hp)
  have spans_columns {i : Nat} {x : ℝ} (hband : a ≤ i ∧ i < a+s)
      (hx : column i x) : spans p s x := by
    obtain ⟨hx1, hx2⟩ := hx
    rw [spans, px]
    have hi1 : (a:ℝ) ≤ i := by exact_mod_cast hband.1
    have hi2 : (i:ℝ) + 1 ≤ (a:ℝ) + s := by exact_mod_cast hband.2
    constructor <;> linarith
  refine ⟨s, P.inventory hs, hpos, ends, tiles.erase s, p, ?_⟩
  constructor
  · intro t ht
    obtain ⟨hts, ht⟩ := Finset.mem_erase.mp ht
    exact Finset.mem_erase.mpr ⟨hts, P.inventory ht⟩
  · intro t ht
    exact P.bounds t (Finset.mem_of_mem_erase ht)
  · intro t ht i hi x hx hxt
    obtain ⟨hts, ht⟩ := Finset.mem_erase.mp ht
    have hp := P.above t ht i hi x hx hxt
    by_cases band : a ≤ i ∧ i < a+s
    · rw [raised, if_pos band, Nat.cast_add]
      have hflat := v.flat i band.1 (lt_of_lt_of_le band.2 ends)
      rw [hflat] at hp ⊢
      by_contra! hlt
      have hst : occupies p s x (p t).2 :=
        ⟨spans_columns band hx, by simpa [py] using hp, by simpa [py] using hlt⟩
      have htp : (0:ℝ) < t := by exact_mod_cast (P.bounds t ht).1
      exact P.disjoint t ht s hs hts x (p t).2 ⟨hxt, le_rfl, by linarith⟩ hst
    · simpa [raised, band] using hp
  · intro t ht u hu
    exact P.disjoint t (Finset.mem_of_mem_erase ht) u (Finset.mem_of_mem_erase hu)
  · intro i hi x hx y hy hyt
    have hmono : h i ≤ raised h a s i := by simp [raised]; split <;> omega
    obtain ⟨t, ht, htc⟩ := P.filled i hi x hx y (le_trans (by exact_mod_cast hmono) hy) hyt
    refine ⟨t, Finset.mem_erase.mpr ⟨?_, ht⟩, htc⟩
    intro hts
    subst t
    have hxi := hx.1
    have hxi' := hx.2
    have sx := htc.1
    rw [spans, px] at sx
    have ha' : a ≤ i := by
      by_contra! hil
      have : (i:ℝ) + 1 ≤ a := by exact_mod_cast hil
      linarith [sx.1]
    have hb' : i < a+s := by
      by_contra! hil
      have : (a:ℝ) + s ≤ i := by exact_mod_cast hil
      linarith [sx.2]
    rw [raised, if_pos ⟨ha',hb'⟩, Nat.cast_add, v.flat i ha' (lt_of_lt_of_le hb' ends)] at hy
    have hy' := htc.2.2
    rw [py] at hy'
    linarith

/-- Project an enclosed interval onto a strip of its own. Its starting terrain
may have an arbitrary shape. Both exterior walls must reach the translated
target, so every square needed below that level lies inside the interval. -/
theorem clip_basin {n T a w base d : Nat} {h : Skyline} {av : Finset Nat}
    (strip : a+w ≤ n) (floor : ∀ i < w, base ≤ h (a+i)) (high : base+d ≤ T)
    (left : 0 < a → base+d ≤ h (a-1)) (right : a+w < n → base+d ≤ h (a+w))
    (hc : Completable n T h av) :
    Completable w d (fun i => h (a+i)-base) (av.filter (· ≤ w)) := by
  classical
  obtain ⟨tiles, p, P⟩ := hc
  let keep (s : Nat) := (a:ℝ) ≤ (p s).1 ∧ (p s).1+s ≤ (a:ℝ)+w ∧ (base:ℝ) ≤ (p s).2
  let q : Positions := fun s => ((p s).1-a, (p s).2-base)
  have shift (s : Nat) (x y : ℝ) : occupies q s x y ↔ occupies p s (x+a) (y+base) := by
    dsimp [occupies, spans, q]
    constructor <;> rintro ⟨⟨h1,h2⟩,h3,h4⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  have shifted_column (i : Nat) (x : ℝ) (hx : column i x) : column (a+i) (x+a) := by
    obtain ⟨hx1,hx2⟩ := hx
    dsimp [column]
    push_cast
    constructor <;> linarith
  refine ⟨tiles.filter keep, q, ?_⟩
  constructor
  · intro s hs
    obtain ⟨ht, h1,h2,_⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨P.inventory ht, by
      have : (s:ℝ) ≤ w := by linarith
      exact_mod_cast this⟩
  · intro s hs
    obtain ⟨ht,h1,h2,_⟩ := Finset.mem_filter.mp hs
    refine ⟨(P.bounds s ht).1, ?_, ?_⟩ <;> dsimp [q] <;> linarith
  · intro s hs i hi x hx hspan
    have ht := (Finset.mem_filter.mp hs).1
    have inside : a+i < n := lt_of_lt_of_le (Nat.add_lt_add_left hi a) strip
    have original_span : spans p s (x+a) := by
      obtain ⟨h1,h2⟩ := hspan
      dsimp [q] at h1 h2
      constructor <;> linarith
    have H := P.above s ht (a+i) inside (x+a) (shifted_column i x hx) original_span
    dsimp [q]
    rw [Nat.cast_sub (floor i hi)]
    linarith
  · intro s hs t ht hst x y hsx htx
    exact P.disjoint s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hst _ _
      ((shift s x y).mp hsx) ((shift t x y).mp htx)
  · intro i hi x hx y hy hyt
    have hib : a+i < a+w := Nat.add_lt_add_left hi a
    have hin := lt_of_lt_of_le hib strip
    have hbi := floor i hi
    have Xcol := shifted_column i x hx
    obtain ⟨hx1,hx2⟩ := hx
    have htop : y+(base:ℝ) < T := by
      have HH : (base:ℝ)+d ≤ T := by exact_mod_cast high
      linarith
    obtain ⟨s,hs,hsxy⟩ := P.filled (a+i) hin (x+a) Xcol (y+base) (by
      change ((h (a+i)-base:Nat):ℝ) ≤ y at hy
      rw [Nat.cast_sub hbi] at hy
      linarith) htop
    obtain ⟨hxspan, hsy, hsyTop⟩ := hsxy
    obtain ⟨pxlo,pxhi⟩ := hxspan
    have hbase := P.above s hs (a+i) hin _ Xcol ⟨pxlo,pxhi⟩
    have bb : (base:ℝ) ≤ (p s).2 := le_trans (by exact_mod_cast hbi) hbase
    have fx : (a:ℝ) ≤ x+a := by
      have : (0:ℝ) ≤ i := by positivity
      linarith
    have gx : x+a < (a:ℝ)+w := by
      have : (i:ℝ)+1 ≤ w := by exact_mod_cast hi
      linarith
    have kleft : (a:ℝ) ≤ (p s).1 := by
      by_contra! hbad
      have hp0 := (P.bounds s hs).2.1
      have ha : 0 < a := by
        by_contra! hh
        have hz : a = 0 := by omega
        simp [hz] at hbad
        linarith
      have hpred : ((a-1:Nat):ℝ)+1 = a := by exact_mod_cast Nat.sub_add_cancel ha
      let z : ℝ := max (p s).1 (a-1:Nat)
      have hza : z < a := max_lt hbad (by linarith)
      have hzcol : column (a-1) z := ⟨le_max_right _ _, by linarith⟩
      have hzs : spans p s z := ⟨le_max_left _ _, by linarith⟩
      have hp := P.above s hs (a-1) (by omega) z hzcol hzs
      have hw : (base:ℝ) + d ≤ h (a-1) := by exact_mod_cast left ha
      linarith
    have kright : (p s).1+s ≤ (a:ℝ)+w := by
      by_contra! hbad
      have hb : a+w < n := by
        have hp := (P.bounds s hs).2.2
        have : (a:ℝ)+w < n := by linarith
        exact_mod_cast this
      have hzs : spans p s (a+w:Nat) := by
        rw [spans, Nat.cast_add]
        constructor <;> linarith
      have hp := P.above s hs (a+w) hb _ (start_column _) hzs
      have hw : (base:ℝ)+d ≤ h (a+w) := by exact_mod_cast right hb
      linarith
    refine ⟨s, Finset.mem_filter.mpr ⟨hs,kleft,kright,bb⟩, (shift s x y).mpr ?_⟩
    exact ⟨⟨pxlo,pxhi⟩, hsy, hsyTop⟩

theorem congr_terrain {n T : Nat} {h g : Skyline} {av : Finset Nat}
    (eq : ∀ i < n, h i = g i) (hc : Completable n T h av) : Completable n T g av := by
  obtain ⟨tiles,p,P⟩ := hc
  refine ⟨tiles,p,⟨P.inventory,P.bounds,?_,P.disjoint,?_⟩⟩
  · intro s hs i hi x hx hspan
    rw [← eq i hi]
    exact P.above s hs i hi x hx hspan
  · intro i hi x hx y hy hyt
    rw [← eq i hi] at hy
    exact P.filled i hi x hx y hy hyt

/-- A flat-bottomed instance of the enclosed basin bound. -/
theorem clip_valley {n T a w d : Nat} {h : Skyline} {av : Finset Nat}
    (v : Valley n T h a (a+w)) (high : h a+d ≤ T)
    (left : 0 < a → h a+d ≤ h (a-1)) (right : a+w < n → h a+d ≤ h (a+w))
    (hc : Completable n T h av) : Completable w d (fun _ => 0) (av.filter (· ≤ w)) := by
  have flat (i : Nat) (hi : i < w) : h (a+i) = h a :=
    v.flat _ (by omega) (Nat.add_lt_add_left hi a)
  apply congr_terrain (h := fun i => h (a+i)-h a)
  · intro i hi
    simp [flat i hi]
  · exact clip_basin v.right (fun i hi => (flat i hi).ge) high left right hc

theorem weaken {n T U : Nat} {h : Skyline} {av bv : Finset Nat} (ht : U ≤ T)
    (hav : av ⊆ bv) (hc : Completable n T h av) : Completable n U h bv := by
  obtain ⟨tiles,p,P⟩ := hc
  exact ⟨tiles,p,⟨fun s hs => hav (P.inventory hs),P.bounds,P.above,P.disjoint,
    fun i hi x hx y hy H => P.filled i hi x hx y hy (lt_of_lt_of_le H (by exact_mod_cast ht))⟩⟩

private theorem base_nonneg {n T : Nat} {h : Skyline} {av tiles : Finset Nat} {p : Positions}
    (P : Packing n T h av tiles p) {s : Nat} (hs : s ∈ tiles) : 0 ≤ (p s).2 := by
  obtain ⟨hpos,hx0,hend⟩ := P.bounds s hs
  have hp : (0:ℝ) < s := by exact_mod_cast hpos
  let x := (p s).1
  have hi : ⌊x⌋₊ < n := (Nat.floor_lt hx0).mpr (by linarith)
  have hx : column ⌊x⌋₊ x := ⟨Nat.floor_le hx0, Nat.lt_floor_add_one x⟩
  have H := P.above s hs _ hi x hx ⟨le_rfl, by dsimp [x]; linarith⟩
  exact le_trans (Nat.cast_nonneg _) H

private theorem slab_separates {n T : Nat} {h : Skyline} {av tiles : Finset Nat} {p : Positions}
    (P : Packing n T h av tiles p) (hn : n ∈ tiles) {s : Nat} (hs : s ∈ tiles) (hsn : s ≠ n) :
    (p s).2 + s ≤ (p n).2 ∨ (p n).2 + n ≤ (p s).2 := by
  obtain ⟨hnpos,hn0,hnr⟩ := P.bounds n hn
  obtain ⟨hspos,hs0,hsr⟩ := P.bounds s hs
  have sn : (0:ℝ) < s := by exact_mod_cast hspos
  have nn : (0:ℝ) < n := by exact_mod_cast hnpos
  have nx : (p n).1 = 0 := by linarith
  by_contra! neg
  set y : ℝ := max (p s).2 (p n).2
  apply P.disjoint s hs n hn hsn (p s).1 y
  · refine ⟨⟨le_rfl, by linarith⟩, le_max_left _ _, ?_⟩
    exact max_lt (by linarith) neg.1
  · refine ⟨⟨by linarith, by linarith⟩, le_max_right _ _, ?_⟩
    exact max_lt neg.2 (by linarith)

/-- A full-width square may be moved underneath the whole packing. If it was
omitted, insert it underneath. The resulting terrain is the constant n and the
rest of the packing need not use size n again. -/
theorem normalize_slab {n T : Nat} {av : Finset Nat}
    (hc : Completable n T (fun _ => 0) av) :
    Completable n T (fun _ => n) (av.erase n) := by
  classical
  obtain ⟨tiles,p,P⟩ := hc
  by_cases hn : n ∈ tiles
  · let q : Positions := fun s => ((p s).1, if (p s).2 < (p n).2 then (p s).2+n else (p s).2)
    let inv : ℝ → ℝ := fun y => if y < (p n).2+n then y-n else y
    have ny := base_nonneg P hn
    have nn : (0:ℝ) < n := by exact_mod_cast (P.bounds n hn).1
    have equiv (s : Nat) (hs : s ∈ tiles) (hsn : s ≠ n) (x y : ℝ) :
        occupies q s x y ↔ occupies p s x (inv y) := by
      have sn : (0:ℝ) < s := by exact_mod_cast (P.bounds s hs).1
      obtain H | H := slab_separates P hn hs hsn
      · have lt : (p s).2 < (p n).2 := by linarith
        simp only [occupies, spans, q, if_pos lt, inv]
        split <;> constructor <;> rintro ⟨hspan, h1,h2⟩ <;> refine ⟨hspan,?_,?_⟩ <;> linarith
      · have lt : ¬ (p s).2 < (p n).2 := by linarith
        simp only [occupies, spans, q, if_neg lt, inv]
        split <;> constructor <;> rintro ⟨hspan,h1,h2⟩ <;> refine ⟨hspan,?_,?_⟩ <;> linarith
    refine ⟨tiles.erase n,q,?_⟩
    constructor
    · intro s hs
      obtain ⟨hsn,hs⟩ := Finset.mem_erase.mp hs
      exact Finset.mem_erase.mpr ⟨hsn,P.inventory hs⟩
    · intro s hs
      exact P.bounds s (Finset.mem_of_mem_erase hs)
    · intro s hs i hi x hx hxc
      obtain ⟨hsn,hs⟩ := Finset.mem_erase.mp hs
      dsimp [q]
      split
      · linarith [base_nonneg P hs]
      · obtain H | H := slab_separates P hn hs hsn
        · have : (0:ℝ) < s := by exact_mod_cast (P.bounds s hs).1
          linarith
        · linarith
    · intro s hs t ht hst x y Hs Ht
      obtain ⟨hsn,hs⟩ := Finset.mem_erase.mp hs
      obtain ⟨htn,ht⟩ := Finset.mem_erase.mp ht
      exact P.disjoint s hs t ht hst x (inv y) ((equiv s hs hsn x y).mp Hs) ((equiv t ht htn x y).mp Ht)
    · intro i hi x hx y hy hyt
      have hinv0 : (0:ℝ) ≤ inv y := by dsimp [inv]; split <;> linarith
      have hinvT : inv y < T := by dsimp [inv]; split <;> linarith
      obtain ⟨s,hs,H⟩ := P.filled i hi x hx (inv y) (by simpa using hinv0) hinvT
      have hsn : s ≠ n := by
        intro heq
        rw [heq] at H
        obtain ⟨_,hbase,htop⟩ := H
        by_cases hy : y < (p n).2+n
        · simp only [inv,if_pos hy] at hbase
          linarith
        · simp only [inv,if_neg hy] at htop
          exact hy htop
      exact ⟨s,Finset.mem_erase.mpr ⟨hsn,hs⟩,(equiv s hs hsn x y).mpr H⟩
  · let q : Positions := fun s => ((p s).1,(p s).2+n)
    have equiv (s : Nat) (x y : ℝ) : occupies q s x y ↔ occupies p s x (y-n) := by
      dsimp [occupies, spans, q]
      constructor <;> rintro ⟨hspan,h1,h2⟩ <;> refine ⟨hspan,?_,?_⟩ <;> linarith
    refine ⟨tiles,q,?_⟩
    constructor
    · intro s hs
      exact Finset.mem_erase.mpr ⟨fun heq => hn (heq ▸ hs),P.inventory hs⟩
    · exact P.bounds
    · intro s hs i hi x hx hxc
      dsimp [q]
      linarith [base_nonneg P hs]
    · intro s hs t ht hst x y Hs Ht
      exact P.disjoint s hs t ht hst _ _ ((equiv s x y).mp Hs) ((equiv t x y).mp Ht)
    · intro i hi x hx y hy hyt
      have h0 : (0:ℝ) ≤ y-n := by linarith
      obtain ⟨s,hs,H⟩ := P.filled i hi x hx (y-n) (by simpa using h0) (by linarith only [hyt,Nat.cast_nonneg (α := ℝ) n])
      exact ⟨s,hs,(equiv s x y).mpr H⟩

/-- A width-w packing omitting side w can always have w complete rows put
below it. This sharpens an upper bound U(w) to U(w)-w for that inventory. -/
theorem prepend_slab {n T : Nat} {av : Finset Nat} (hn : 0 < n) (absent : n ∉ av)
    (hc : Completable n T (fun _ => 0) av) :
    Completable n (T+n) (fun _ => 0) (insert n av) := by
  classical
  obtain ⟨tiles,p,P⟩ := hc
  let q : Positions := fun s => if s = n then (0,0) else ((p s).1,(p s).2+n)
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have mem_ne {s : Nat} (hs : s ∈ tiles) : s ≠ n := fun e => absent (e ▸ P.inventory hs)
  have shift {s : Nat} (hs : s ∈ tiles) (x y : ℝ) :
      occupies q s x y ↔ occupies p s x (y-n) := by
    simp only [occupies,spans,q,if_neg (mem_ne hs)]
    constructor <;> rintro ⟨hspan,h1,h2⟩ <;> refine ⟨hspan,?_,?_⟩ <;> linarith
  have out {s : Nat} (hs : s ∈ tiles) {x y : ℝ} (occ : occupies q s x y) : (n:ℝ) ≤ y := by
    have hbase := ((shift hs x y).mp occ).2.1
    linarith [base_nonneg P hs]
  refine ⟨insert n tiles,q,?_⟩
  constructor
  · exact Finset.insert_subset_insert _ P.inventory
  · intro s hs
    obtain rfl | hs := Finset.mem_insert.mp hs
    · simp [q,hn]
    · simpa [q,mem_ne hs] using P.bounds s hs
  · intro s hs i hi x hx hspan
    obtain rfl | hs := Finset.mem_insert.mp hs
    · simp [q]
    · simp only [q,if_neg (mem_ne hs), Nat.cast_zero]
      linarith [base_nonneg P hs]
  · intro s hs t ht hst x y Hs Ht
    obtain heq | hs := Finset.mem_insert.mp hs
    · subst s
      have ht' := (Finset.mem_insert.mp ht).resolve_left (Ne.symm hst)
      have hy := Hs.2.2
      simp only [q,if_pos rfl,zero_add] at hy
      exact (not_lt_of_ge (out ht' Ht)) hy
    · obtain heq | ht := Finset.mem_insert.mp ht
      · subst t
        have hy := Ht.2.2
        simp only [q,if_pos rfl,zero_add] at hy
        exact (not_lt_of_ge (out hs Hs)) hy
      · exact P.disjoint s hs t ht hst _ _ ((shift hs x y).mp Hs) ((shift ht x y).mp Ht)
  · intro i hi x hx y hy hyt
    by_cases below : y < n
    · refine ⟨n,Finset.mem_insert_self _ _,?_⟩
      have hh : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
      obtain ⟨hx1,hx2⟩ := hx
      have h0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
      simp only [occupies,spans,q,if_pos rfl,zero_add]
      refine ⟨⟨by linarith,by linarith⟩,by simpa using hy,below⟩
    · have hT : y-n < (T:ℝ) := by
        rw [Nat.cast_add] at hyt
        linarith
      obtain ⟨s,hs,H⟩ := P.filled i hi x hx (y-n) (by simpa using (sub_nonneg.mpr (le_of_not_gt below))) hT
      exact ⟨s,Finset.mem_insert_of_mem hs,(shift hs x y).mpr H⟩

/-- The universal condition on a plateau is bounded by its right endpoint. -/
def valleyCheck (n T : Nat) (h : Skyline) (a b : Nat) : Bool :=
  decide (a < b ∧ b ≤ n ∧ h a < T ∧ (∀ i : Fin b, a ≤ i.val → h i.val = h a) ∧
    (0 < a → h a < h (a-1)) ∧ (b < n → h a < h b))

theorem valleyCheck_sound {n T a b : Nat} {h : Skyline} (ok : valleyCheck n T h a b = true) :
    Valley n T h a b := by
  obtain ⟨hn, hr, hl, hf, hleft, hright⟩ := of_decide_eq_true ok
  exact ⟨hn, hr, hl, fun i ha hi => hf ⟨i,hi⟩ ha, hleft, hright⟩

/-- A reflected exhaustion check. The guide supplies candidate endpoints only.
A cut is used with a separately proved upper-bound lemma. Running out of fuel
fails the check. -/
def rejects (n T : Nat) (guide : Skyline → Finset Nat → Nat × Nat)
    (cut : Skyline → Finset Nat → Bool) : Nat → Skyline → Finset Nat → Bool
  | 0, _, _ => false
  | fuel+1, h, av =>
    if cut h av then true else
    let (a,b) := guide h av
    valleyCheck n T h a b &&
      decide (∀ s ∈ av, 0 < s → a+s ≤ b → rejects n T guide cut fuel (raised h a s) (av.erase s) = true)

theorem rejects_sound {n T : Nat} {guide : Skyline → Finset Nat → Nat × Nat}
    {cut : Skyline → Finset Nat → Bool}
    (cut_sound : ∀ h av, cut h av = true → ¬ Completable n T h av) :
    ∀ fuel h av, rejects n T guide cut fuel h av = true → ¬ Completable n T h av := by
  intro fuel
  induction fuel with
  | zero => simp [rejects]
  | succ fuel ih =>
    intro h av hrej complete
    by_cases hc : cut h av = true
    · exact cut_sound h av hc complete
    · obtain ⟨a,b,hab⟩ : ∃ a b, guide h av = (a,b) := ⟨_, _, Prod.mk.eta.symm⟩
      simp only [rejects, hc, Bool.false_eq_true, ↓reduceIte, hab, Bool.and_eq_true,
        decide_eq_true_eq] at hrej
      obtain ⟨s, hs, hpos, hfits, rest⟩ := extract_valley (valleyCheck_sound hrej.1) complete
      exact ih _ _ (hrej.2 s hs hpos hfits) rest

def findValley (n T : Nat) (h : Skyline) (_ : Finset Nat) : Nat × Nat :=
  let pairs := (List.range n).flatMap fun k => (List.range (n-k)).map fun a => (a,a+k+1)
  (pairs.find? fun ab => valleyCheck n T h ab.1 ab.2).getD (0,0)

def plainReject (n T : Nat) : Bool :=
  rejects n T (findValley n T) (fun _ _ => false) (n+1) (fun _ => n) ((stock n).erase n)

theorem plainReject_sound {n T : Nat} (cert : plainReject n T = true) : ¬ Achievable n T := by
  intro h
  exact rejects_sound (cut := fun _ _ => false) (by simp) _ _ _ cert
    (normalize_slab (achievable_completable h))

set_option maxRecDepth 100000 in
example : plainReject 7 13 = true := by decide +kernel

#print axioms extract_valley
#print axioms clip_basin
#print axioms normalize_slab
#print axioms prepend_slab
#print axioms plainReject_sound
end A350417
