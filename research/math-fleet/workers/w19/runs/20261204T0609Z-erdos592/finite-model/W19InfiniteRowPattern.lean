/- SPDX-License-Identifier: Apache-2.0
Eventually positive rows on two prescribed infinite reservoirs contain
an all-positive rectangle or an exact infinite bipartite half-graph.
-/
import W19GamePrediction
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Lattice.Fold
namespace W19InfiniteRowPattern
open Filter W19GamePrediction

private theorem stretch (D : ℕ→ℕ→Prop) (eventual : ∀ᶠ i in atTop,∀ᶠ j in atTop,D i j) :
    ∃ h : ℕ→ℕ,StrictMono h ∧ ∀ i j,i<j → D (h i) (h j) := by
  classical
  obtain ⟨m,hm⟩ := eventually_atTop.mp eventual
  have bounds (i : ℕ) : ∃ q,∀ j≥q, m≤i → D i j := by
    by_cases mi : m≤i
    · obtain ⟨q,hq⟩ := eventually_atTop.mp (hm i mi)
      exact ⟨q,fun j hj _ => hq j hj⟩
    · exact ⟨0,fun _ _ hi => (mi hi).elim⟩
  choose q hq using bounds
  let next (n : ℕ) := max (n+1) ((Finset.range (n+1)).sup q)
  let h : ℕ→ℕ := Nat.rec m (fun _ n => next n)
  have step (n : ℕ) : h n<h (n+1) := (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have mono := strictMono_nat_of_lt_succ step
  refine ⟨h,mono,?_⟩
  intro i j ij
  cases j with
  | zero => omega
  | succ j =>
    have up : h i≤h j := mono.monotone (by omega)
    have iq : q (h i)≤(Finset.range (h j+1)).sup q := Finset.le_sup (Finset.mem_range.mpr (by omega))
    exact hq (h i) _ (iq.trans (le_max_right _ _)) (mono.monotone (Nat.zero_le i))

private theorem lowerColor (R : ℕ→ℕ→Prop) :
    ∃ (s : ℕ→ℕ) (v : Bool),StrictMono s ∧
      ∀ᶠ i in atTop,∀ᶠ j in atTop, (R (s j) (s i) ↔ v=true) := by
  let p : PairGame := .builder (fun i => .builder (fun j => .terminal (R j i)))
  obtain ⟨s,hs,yes,no⟩ := p.realize
  by_cases truth : p.value
  · have pos : ∀ᶠ i in atTop,∀ᶠ j in atTop,R (s j) (s i) := yes truth
    exact ⟨s,true,hs,by simpa using pos⟩
  · have neg : ∀ᶠ i in atTop,∀ᶠ j in atTop,¬ R (s j) (s i) := no truth
    exact ⟨s,false,hs,by simpa using neg⟩

/-- The two index maps are strictly increasing. In the second outcome the
diagonal is negative, including the initial pair. -/
theorem sequences (R : ℕ→ℕ→Prop) (rows : ∀ i,∀ᶠ j in atTop,R i j) :
    ∃ (c b : ℕ→ℕ),StrictMono c ∧ StrictMono b ∧
      ((∀ i j,R (c i) (b j)) ∨ (∀ i j,R (c i) (b j) ↔ i<j)) := by
  obtain ⟨s,v,mono,color⟩ := lowerColor R
  have up (i : ℕ) : ∀ᶠ j in atTop,R (s i) (s j) := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (rows (s i))
    exact eventually_atTop.mpr ⟨n,fun j hj => hn _ (hj.trans (mono.id_le j))⟩
  have pair : ∀ᶠ i in atTop,∀ᶠ j in atTop,R (s i) (s j) ∧ (R (s j) (s i) ↔ v=true) :=
    color.mono fun i hi => (up i).and hi
  obtain ⟨t,ht,good⟩ := stretch _ pair
  let u := s∘t
  have hu : StrictMono u := mono.comp ht
  let odd (i : ℕ) := 2*i+1
  let even (i : ℕ) := 2*i
  have ho : StrictMono odd := fun i j hij => by dsimp [odd];omega
  have he : StrictMono even := fun i j hij => by dsimp [even];omega
  refine ⟨u∘odd,u∘even,hu.comp ho,hu.comp he,?_⟩
  cases v with
  | true =>
    left;intro i j
    by_cases ij : i<j
    · exact (good (odd i) (even j) (by dsimp [odd,even];omega)).1
    · exact (good (even j) (odd i) (by dsimp [odd,even];omega)).2.mpr rfl
  | false =>
    right;intro i j
    by_cases ij : i<j
    · exact ⟨fun _ => ij,fun _ => (good (odd i) (even j) (by dsimp [odd,even];omega)).1⟩
    · have neg := (good (even j) (odd i) (by dsimp [odd,even];omega)).2
      exact ⟨fun a => Bool.noConfusion (neg.mp a),fun h => (ij h).elim⟩

/-- Increasing enumerations of the prescribed row and column reservoirs. -/
def InReservoirs (C B : Set ℕ) (c b : ℕ→ℕ) : Prop :=
  StrictMono c ∧ StrictMono b ∧ (∀ i,c i∈C) ∧ ∀ j,b j∈B

theorem within (R : ℕ→ℕ→Prop) (C B : Set ℕ) (ci : C.Infinite) (bi : B.Infinite)
    (rows : ∀ i∈C,∀ᶠ j in atTop,j∈B → R i j) :
    ∃ c b,InReservoirs C B c b ∧
      ((∀ i j,R (c i) (b j)) ∨ (∀ i j,R (c i) (b j) ↔ i<j)) := by
  classical
  let a := Nat.nth (·∈C)
  let d := Nat.nth (·∈B)
  have ma : StrictMono a := Nat.nth_strictMono ci
  have md : StrictMono d := Nat.nth_strictMono bi
  have ha (i : ℕ) : a i∈C := Nat.nth_mem_of_infinite ci i
  have hd (i : ℕ) : d i∈B := Nat.nth_mem_of_infinite bi i
  have ready (i : ℕ) : ∀ᶠ j in atTop,R (a i) (d j) := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (rows _ (ha i))
    exact eventually_atTop.mpr ⟨n,fun j hj => hn _ (hj.trans (md.id_le j)) (hd j)⟩
  obtain ⟨c,b,mc,mb,out⟩ := sequences (fun i j => R (a i) (d j)) ready
  exact ⟨a∘c,d∘b,⟨ma.comp mc,md.comp mb,fun i => ha _,fun i => hd _⟩,out⟩

/-- Failure of an all-true infinite rectangle yields both diagonal conventions
on the original reservoirs. The weak convention shifts the column subsequence. -/
theorem noRectangle (R : ℕ→ℕ→Prop) (C B : Set ℕ) (ci : C.Infinite) (bi : B.Infinite)
    (rows : ∀ i∈C,∀ᶠ j in atTop,j∈B → R i j)
    (no : ¬ ∃ c b,InReservoirs C B c b ∧ ∀ i j,R (c i) (b j)) :
    ∃ c b,InReservoirs C B c b ∧
      (∀ i j,R (c i) (b j) ↔ i<j) ∧ (∀ i j,R (c i) (b (j+1)) ↔ i≤j) := by
  obtain ⟨c,b,inc,h⟩ := within R C B ci bi rows
  obtain rect|half := h
  · exact (no ⟨c,b,inc,rect⟩).elim
  · exact ⟨c,b,inc,half,fun i j => (half i (j+1)).trans Nat.lt_succ_iff⟩
end W19InfiniteRowPattern
