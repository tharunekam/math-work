import RankWindow
import SuffixSearch

namespace FourTermInterval.DensitySweep
open Rank15

/-- Absolute indices in the 90-position interval. Chunks in a cover have at most 15 terms. -/
structure Chunk where
  start : Nat
  step : Nat
  width : Nat

def Chunk.points (c : Chunk) := affinePoints c.start c.step c.width

def Chunk.soundGeometry (c : Chunk) : Bool :=
  decide (0<c.step ∧ c.width≤15 ∧ c.start+(c.width-1)*c.step<90)

def validCover (chunks : List Chunk) : Bool :=
  chunks.all Chunk.soundGeometry &&
    (List.range' 45 45).all (fun i => (chunks.flatMap Chunk.points).contains i)

def coverBound (xs : List Nat) (chunks : List Chunk) : Nat :=
  (chunks.map (fun c => rank (extract xs.contains c.start c.step c.width))).sum

abbrev AffineRankSound : Prop :=
  ∀ {s t available : Nat → Bool} {a d w : Nat}, Free s 90 → 0<d → w≤15 →
    (∀ i, i<w → a+i*d<90) →
    (∀ i, i<w → t (a+i*d)=true → s (a+i*d)=true) →
    (∀ i, i<w → t (a+i*d)=true → available (a+i*d)=true) →
    (affinePoints a d w).countP t ≤ rank (extract available a d w)

theorem coverBound_sound (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (xs : List Nat) (nd : xs.Nodup) (inside : ∀ i ∈ xs, 45≤i ∧ i<90)
    (chunks : List Chunk) (valid : validCover chunks = true) : xs.countP s ≤ coverBound xs chunks := by
  have both : chunks.all Chunk.soundGeometry = true ∧
      (List.range' 45 45).all (fun i => (chunks.flatMap Chunk.points).contains i) = true := by
    simpa only [validCover,Bool.and_eq_true] using valid
  obtain ⟨geometry, covers⟩ := both
  let active := fun i => s i && xs.contains i
  have countPart (c : Chunk) (hc : c ∈ chunks) :
      c.points.countP active ≤ rank (extract xs.contains c.start c.step c.width) := by
    have legal := List.all_eq_true.mp geometry c hc
    simp only [Chunk.soundGeometry, decide_eq_true_eq] at legal
    apply table free legal.1 legal.2.1
    · intro i hi
      have bnd := Nat.mul_le_mul_right c.step (show i≤c.width-1 by omega)
      omega
    · intro i hi taken
      have h : s (c.start+i*c.step) = true ∧ xs.contains (c.start+i*c.step) = true := by simpa only [active,Bool.and_eq_true] using taken
      exact h.1
    · intro i hi taken
      have h : s (c.start+i*c.step) = true ∧ xs.contains (c.start+i*c.step) = true := by simpa only [active,Bool.and_eq_true] using taken
      exact h.2
  have subsets : xs.countP s ≤ (chunks.flatMap Chunk.points).countP active := by
    simp only [List.countP_eq_length_filter]
    apply (List.filter_sublist.nodup nd).length_le_of_subset
    intro i hi
    obtain ⟨hx,hs⟩ := List.mem_filter.mp hi
    have inRange : i ∈ List.range' 45 45 := List.mem_range'_1.mpr (inside i hx)
    have contains := List.contains_iff_mem.mp (List.all_eq_true.mp covers i inRange)
    exact List.mem_filter.mpr ⟨contains,by simp [active,hs,hx]⟩
  apply Nat.le_trans subsets
  clear subsets geometry covers valid inside nd
  induction chunks with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have h := countPart c (by simp)
    have tail := ih (fun g hg => countPart g (List.mem_cons_of_mem _ hg))
    simpa only [List.flatMap_cons,List.countP_append,coverBound,List.map_cons,List.sum_cons] using Nat.add_le_add h tail

def partitionBound (parts : List (List Chunk)) (xs : List Nat) : Nat :=
  (parts.map (coverBound xs)).foldl Nat.min xs.length

private theorem foldMin (n seed : Nat) (xs : List Nat) (initial : n≤seed) (all : ∀ x∈xs,n≤x) :
    n ≤ xs.foldl Nat.min seed := by
  induction xs generalizing seed with
  | nil => exact initial
  | cons x xs ih =>
    apply ih
    · exact Nat.le_min.mpr ⟨initial,all x (by simp)⟩
    · exact fun u h => all u (List.mem_cons_of_mem _ h)

theorem partitionBound_sound (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (parts : List (List Chunk)) (all : parts.all validCover = true)
    (xs : List Nat) (nd : xs.Nodup) (inside : ∀ i∈xs, 45≤i ∧ i<90) :
    xs.countP s ≤ partitionBound parts xs := by
  apply foldMin _ _ _ List.countP_le_length
  intro x hx
  obtain ⟨piece,hp,rfl⟩ := List.mem_map.mp hx
  exact coverBound_sound table free xs nd inside piece (List.all_eq_true.mp all piece hp)

#print axioms partitionBound_sound
end FourTermInterval.DensitySweep
