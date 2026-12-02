module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Erase
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.List.Nodup

@[expose] public section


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

namespace Event

structure Tile where
  x : Nat
  y : Nat
  s : Nat
  deriving DecidableEq

def Tile.covers (p : Tile) (i j : Nat) : Prop :=
  p.x ≤ i ∧ i < p.x + p.s ∧ p.y ≤ j ∧ j < p.y + p.s

structure GridPacking (n H : Nat) (tiles : List Tile) : Prop where
  sizes : (tiles.map Tile.s).Nodup
  bounds : ∀ p ∈ tiles, 0 < p.s ∧ p.s < n ∧ p.x + p.s ≤ n ∧ p.y < H
  cover : ∀ j < H, ∀ i < n, ∃ p ∈ tiles, p.covers i j
  disjoint : ∀ p ∈ tiles, ∀ q ∈ tiles, p.s ≠ q.s →
    ∀ i j, p.covers i j → ¬ q.covers i j

/-- Sampling a half-open interval of integer length at integer coordinates. -/
private theorem ceil_interval {a : ℝ} (ha : 0 ≤ a) (s i : Nat) :
    (⌈a⌉₊ ≤ i ∧ i < ⌈a⌉₊ + s) ↔ (a ≤ i ∧ (i : ℝ) < a + s) := by
  rw [← Nat.ceil_add_natCast ha, Nat.ceil_le, Nat.lt_ceil]

private noncomputable def sample (n : Nat) (p : Positions) (s : Nat) : Tile :=
  ⟨⌈(p s).1⌉₊, ⌈(p s).2 - n⌉₊, s⟩

private theorem sample_covers {n : Nat} {p : Positions} {s : Nat}
    (hx : 0 ≤ (p s).1) (hy : (n : ℝ) ≤ (p s).2) (i j : Nat) :
    (sample n p s).covers i j ↔ occupies p s i ((n : ℝ) + j) := by
  change (⌈(p s).1⌉₊ ≤ i ∧ i < ⌈(p s).1⌉₊ + s ∧ ⌈(p s).2 - n⌉₊ ≤ j ∧
    j < ⌈(p s).2 - n⌉₊ + s) ↔
    ((p s).1 ≤ i ∧ (i : ℝ) < (p s).1 + s) ∧
      (p s).2 ≤ (n : ℝ) + j ∧ (n : ℝ) + j < (p s).2 + s
  rw [← and_assoc, ceil_interval hx, ceil_interval (sub_nonneg.mpr hy)]
  constructor <;> rintro ⟨hx',hy',ht⟩ <;> refine ⟨hx',?_,?_⟩ <;> linarith

/-- Sampling at integer lattice points gives grid squares with the same sizes.
Tiles starting above the target have no sampled cells in the required rows. -/
theorem toGridPacking {n H : Nat} (_hn : 0 < n) (_hH : 0 < H)
    (hab : Achievable n (n+H)) : ∃ tiles, GridPacking n H tiles := by
  classical
  obtain ⟨tiles,p,P⟩ := normalize_slab (achievable_completable hab)
  have base (s : Nat) (hs : s ∈ tiles) : (n : ℝ) ≤ (p s).2 := by
    obtain ⟨hpos,hx,hend⟩ := P.bounds s hs
    have sp : (0 : ℝ) < s := by exact_mod_cast hpos
    let x := (p s).1
    have hi : ⌊x⌋₊ < n := (Nat.floor_lt hx).mpr (by linarith)
    have hxcol : column ⌊x⌋₊ x := ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩
    exact P.above s hs _ hi x hxcol ⟨le_rfl, by dsimp [x]; linarith⟩
  let active := tiles.filter fun s => (sample n p s).y < H
  refine ⟨active.toList.map (sample n p), ?_⟩
  have span (s : Nat) (hs : s ∈ tiles) (i j : Nat) :=
    sample_covers (p := p) (P.bounds s hs).2.1 (base s hs) i j
  constructor
  · simpa [List.map_map,sample,Function.comp_def] using active.nodup_toList
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hs,hy⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hs)
    obtain ⟨hpos,hx,hend⟩ := P.bounds s hs
    obtain ⟨hne,hstock⟩ := Finset.mem_erase.mp (P.inventory hs)
    have hle := Finset.mem_range.mp (Finset.mem_erase.mp hstock).2
    refine ⟨hpos,by change s < n; omega,?_,hy⟩
    change ⌈(p s).1⌉₊ + s ≤ n
    rwa [← Nat.ceil_add_natCast hx, Nat.ceil_le]
  · intro j hj i hi
    have hcol : column i i := by simp [column]
    have hy : (n : ℝ) ≤ (n : ℝ) + j := by simp
    have hyt : (n : ℝ) + j < ((n+H : Nat) : ℝ) := by exact_mod_cast Nat.add_lt_add_left hj n
    obtain ⟨s,hs,hocc⟩ := P.filled i hi i hcol _ hy hyt
    have hcov := (span s hs i j).mpr hocc
    refine ⟨sample n p s, List.mem_map.mpr ⟨s,Finset.mem_toList.mpr ?_,rfl⟩,hcov⟩
    exact Finset.mem_filter.mpr ⟨hs,lt_of_le_of_lt hcov.2.2.1 hj⟩
  · intro u hu v hv hne i j huocc hvocc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have hs := (Finset.mem_filter.mp (Finset.mem_toList.mp hs)).1
    have ht := (Finset.mem_filter.mp (Finset.mem_toList.mp ht)).1
    exact P.disjoint s hs t ht hne _ _ ((span s hs i j).mp huocc) ((span t ht i j).mp hvocc)

instance (p : Tile) (i j : Nat) : Decidable (p.covers i j) := by
  unfold Tile.covers
  infer_instance

/-- The sum of the side lengths of the squares meeting integer row j. -/
def rowWidth (tiles : List Tile) (j : Nat) : Nat :=
  (tiles.map fun p => if p.y ≤ j ∧ j < p.y + p.s then p.s else 0).sum

theorem GridPacking.unique_at {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    {p q : Tile} (hp : p ∈ tiles) (hq : q ∈ tiles) {i j : Nat}
    (pc : p.covers i j) (qc : q.covers i j) : p = q := by
  by_cases heq : p.s = q.s
  · exact List.inj_on_of_nodup_map G.sizes hp hq heq
  · exact (G.disjoint p hp q hq heq i j pc qc).elim

/-- Counting the occupied integer cells at height j in the two possible
orders yields conservation of horizontal width. -/
theorem GridPacking.row_sum {n H : Nat} {tiles : List Tile}
    (G : GridPacking n H tiles) {j : Nat} (hj : j < H) : rowWidth tiles j = n := by
  classical
  have column_sum {i : Nat} (hi : i < n) :
      (∑ p ∈ tiles.toFinset, if p.covers i j then 1 else 0) = 1 := by
    obtain ⟨p,hp,pc⟩ := G.cover j hj i hi
    rw [Finset.sum_eq_single_of_mem p (List.mem_toFinset.mpr hp), if_pos pc]
    intro q hq hqp
    exact if_neg fun qc => hqp (G.unique_at (List.mem_toFinset.mp hq) hp qc pc)
  have tile_sum {p : Tile} (hp : p ∈ tiles) :
      (∑ i ∈ Finset.range n, if p.covers i j then 1 else 0) =
        (if p.y ≤ j ∧ j < p.y + p.s then p.s else 0) := by
    rw [← Finset.card_filter]
    by_cases hv : p.y ≤ j ∧ j < p.y + p.s
    · rw [if_pos hv]
      have interval : (Finset.range n).filter (fun i => p.covers i j) =
          Finset.Ico p.x (p.x + p.s) := by
        apply Finset.ext
        intro i
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨_,hx,hx',_⟩
          exact ⟨hx,hx'⟩
        · rintro ⟨hx,hx'⟩
          exact ⟨lt_of_lt_of_le hx' (G.bounds p hp).2.2.1,hx,hx',hv⟩
      rw [interval, Nat.card_Ico]
      omega
    · simp [Tile.covers,hv]
  rw [rowWidth, ← List.sum_toFinset _ (List.Nodup.of_map Tile.s G.sizes)]
  calc
    _ = ∑ p ∈ tiles.toFinset, ∑ i ∈ Finset.range n, if p.covers i j then 1 else 0 :=
      Finset.sum_congr rfl fun p hp => (tile_sum (List.mem_toFinset.mp hp)).symm
    _ = ∑ i ∈ Finset.range n, ∑ p ∈ tiles.toFinset, if p.covers i j then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ _i ∈ Finset.range n, 1 :=
      Finset.sum_congr rfl fun _ hi => column_sum (Finset.mem_range.mp hi)
    _ = n := by simp

def startsWidth (tiles : List Tile) (j : Nat) : Nat :=
  (tiles.map fun p => if p.y = j then p.s else 0).sum

def endsWidth (tiles : List Tile) (j : Nat) : Nat :=
  (tiles.map fun p => if p.y + p.s = j then p.s else 0).sum

/-- Each square either persists, begins, ends, or avoids the transition. -/
theorem rowWidth_step (tiles : List Tile) (j : Nat) :
    rowWidth tiles (j+1) + endsWidth tiles (j+1) =
    rowWidth tiles j + startsWidth tiles (j+1) := by
  induction tiles with
  | nil => simp [rowWidth,startsWidth,endsWidth]
  | cons p tiles ih =>
    have tile :
        (if p.y ≤ j+1 ∧ j+1 < p.y+p.s then p.s else 0) +
        (if p.y+p.s = j+1 then p.s else 0) =
        (if p.y ≤ j ∧ j < p.y+p.s then p.s else 0) +
        (if p.y = j+1 then p.s else 0) := by split_ifs <;> omega
    simp only [rowWidth,endsWidth,startsWidth,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Initial squares partition the ground row by width. -/
theorem GridPacking.starts_zero {n H : Nat} {tiles : List Tile}
    (G : GridPacking n H tiles) (hH : 0 < H) : startsWidth tiles 0 = n := by
  rw [← G.row_sum hH]
  unfold startsWidth rowWidth
  congr 1
  apply List.map_congr_left
  intro p hp
  have sp := (G.bounds p hp).1
  split_ifs <;> omega

/-- At a positive event level below the target, exactly the width released by
ending squares is used by newly starting squares. -/
theorem GridPacking.event_balance {n H : Nat} {tiles : List Tile}
    (G : GridPacking n H tiles) {j : Nat} (hj0 : 0 < j) (hj : j < H) :
    startsWidth tiles j = endsWidth tiles j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have step := rowWidth_step tiles k
  have a := G.row_sum (by omega : k < H)
  have b := G.row_sum hj
  rw [b,a] at step
  exact (Nat.add_left_cancel step).symm

private theorem start_le {tiles : List Tile} {p : Tile} (hp : p ∈ tiles) :
    p.s ≤ startsWidth tiles p.y := by
  induction tiles with
  | nil => simp at hp
  | cons q tiles ih =>
    obtain rfl | hp := List.mem_cons.mp hp
    · simp [startsWidth]
    · have h := ih hp
      simp only [startsWidth,List.map_cons,List.sum_cons] at h ⊢
      omega

private theorem endsWidth_zero {tiles : List Tile} {j : Nat}
    (none : ∀ q ∈ tiles, q.y + q.s ≠ j) : endsWidth tiles j = 0 := by
  induction tiles with
  | nil => rfl
  | cons q tiles ih =>
    have nq := none q (by simp)
    have nt := ih fun t ht => none t (by simp [ht])
    simpa [endsWidth,nq] using nt

/-- Every positive start below the target occurs at the end of an earlier
square. In particular no start can occur before the first available end. -/
theorem GridPacking.start_has_predecessor {n H : Nat} {tiles : List Tile}
    (G : GridPacking n H tiles) {p : Tile} (hp : p ∈ tiles) (hy : 0 < p.y) :
    ∃ q ∈ tiles, q.y < p.y ∧ q.y + q.s = p.y := by
  have hpy := (G.bounds p hp).2.2.2
  have hsize := (G.bounds p hp).1
  have bal := G.event_balance hy hpy
  have lower := start_le hp
  by_contra! missing
  have zero := endsWidth_zero (j := p.y) fun q hq he => by
    have hqsize := (G.bounds q hq).1
    exact missing q hq (by omega) he
  omega

/-- For any already processed height t, a square starting later must wait at
least until one of the squares active at t releases its width. -/
theorem GridPacking.start_waits_for_release {n H : Nat} {tiles : List Tile}
    (G : GridPacking n H tiles) {p : Tile} (hp : p ∈ tiles) {t : Nat} (ht : t < p.y) :
    ∃ q ∈ tiles, q.y ≤ t ∧ t < q.y + q.s ∧ q.y + q.s ≤ p.y := by
  suffices aux : ∀ y, ∀ u ∈ tiles, u.y = y → t < y →
      ∃ q ∈ tiles, q.y ≤ t ∧ t < q.y + q.s ∧ q.y + q.s ≤ y from
    aux p.y p hp rfl ht
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro u hu hyy hty
    obtain ⟨v,hv,early,stop⟩ := G.start_has_predecessor hu (by omega)
    by_cases head : v.y ≤ t
    · exact ⟨v,hv,head,by omega,by omega⟩
    · obtain ⟨q,hq,hqy,live,hend⟩ := ih v.y (by omega) v hv rfl (by omega)
      exact ⟨q,hq,hqy,live,by omega⟩

#print axioms toGridPacking
#print axioms GridPacking.row_sum
#print axioms GridPacking.starts_zero
#print axioms GridPacking.event_balance
#print axioms GridPacking.start_has_predecessor
#print axioms GridPacking.start_waits_for_release

end Event
end A350417
