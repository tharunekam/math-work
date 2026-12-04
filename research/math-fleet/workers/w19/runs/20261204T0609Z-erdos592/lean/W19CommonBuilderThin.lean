/- SPDX-License-Identifier: Apache-2.0
One thinning realizes countably many winning positions and enforces an
increasing list of constraints against every earlier physical option.
The underlying allowed-position argument is due to @aliuyar1234, Erdős
591, upstream 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19SplittingBarrier
namespace W19CommonBuilderThin
open Filter Set W19GamePrediction

theorem realizeOn (f : ℕ→ℕ) (t : PairGame)
    (keep : ∀ p : List ℕ,∀ᶠ k in atTop,f k ∈ (t.position p).allowed)
    (h : t.value) : t.outcome f true := by
  induction t with
  | terminal => exact h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih i (fun p => keep (i::p)) hi⟩
  | builder t ih =>
    exact (keep []).mono fun k hk => ih _ (fun p => keep (f k::p)) (hk.mpr h)

theorem select (games : ℕ→PairGame) (U : ℕ→Set ℕ) (V : ℕ→ℕ→Set ℕ)
    (goodU : ∀ i,U i∈hyperfilter ℕ) (goodV : ∀ i j,V i j∈hyperfilter ℕ) :
    ∃ g : ℕ→ℕ,StrictMono g ∧ (∀ i,(games i).value → (games i).outcome g true) ∧
      ∀ n i,i≤n → g n∈U i ∧ ∀ j<n,g n∈V i (g j) := by
  classical
  let master := PairGame.architect games
  let idx := Encodable.encode (α := List ℕ)
  let B (i : ℕ) := (master.position ((Encodable.decode (α := List ℕ) i).getD [])).allowed
  have pick (n b : ℕ) : ∃ x : ℕ,b<x ∧ ∀ i≤n,x∈B i ∧ x∈U i ∧ ∀ j≤b,x∈V i j := by
    have big : ∀ᶠ x : ℕ in hyperfilter ℕ,b<x := Nat.hyperfilter_le_atTop (eventually_gt_atTop b)
    have all : ∀ᶠ x in hyperfilter ℕ,∀ i∈Finset.range (n+1),
        x∈B i ∧ x∈U i ∧ ∀ j∈Finset.range (b+1),x∈V i j := by
      apply (Finset.eventually_all _).mpr
      intro i _
      have keep : ∀ᶠ x in hyperfilter ℕ,x∈B i := PairGame.allowed_mem _
      have valid : ∀ᶠ x in hyperfilter ℕ,x∈U i := goodU i
      exact keep.and (valid.and ((Finset.eventually_all _).mpr fun j _ => goodV i j))
    obtain ⟨x,hx,ok⟩ := (big.and all).exists
    refine ⟨x,hx,fun i hi => ?_⟩
    obtain ⟨hb,hu,hv⟩ := ok i (Finset.mem_range.mpr (by omega))
    exact ⟨hb,hu,fun j hj => hv j (Finset.mem_range.mpr (by omega))⟩
  choose next hn hk using pick
  let g : ℕ→ℕ := Nat.rec (next 0 0) fun k last => next (k+1) last
  have mono : StrictMono g := strictMono_nat_of_lt_succ fun k => hn (k+1) (g k)
  have keep (p : List ℕ) : ∀ᶠ k in atTop,g k∈(master.position p).allowed := by
    filter_upwards [eventually_ge_atTop (idx p+1)] with k h
    cases k with
    | zero => omega
    | succ k =>
      have ok := (hk (k+1) (g k) (idx p) (by omega)).1
      simpa [g,B,idx] using ok
  refine ⟨g,mono,fun i => realizeOn g (games i) (fun p => keep (i::p)),?_⟩
  intro n i hi
  cases n with
  | zero => exact ⟨(hk 0 0 i hi).2.1,fun j h => (Nat.not_lt_zero j h).elim⟩
  | succ n =>
    obtain ⟨_,u,v⟩ := hk (n+1) (g n) i hi
    exact ⟨u,fun j h => v _ (mono.monotone (by omega))⟩

end W19CommonBuilderThin
