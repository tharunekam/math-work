/- SPDX-License-Identifier: Apache-2.0
At a splitting Builder node one sequence of actual options realizes all
the exact child observations, pairwise distinctly, on that same sequence.
Diagonalization of all legal game positions follows the accepted Erdős
591 construction by @aliuyar1234 (upstream 618a8ba165fb9d0097808c5bf546444d1790f289).
-/
import W19DivergingBuilder
namespace W19DivergingSequence
open Set Filter W19GamePrediction W19DivergingBuilder

private theorem realizeOn (f : ℕ→ℕ) (t : PairGame)
    (keep : ∀ p : List ℕ,∀ᶠ k in atTop,f k ∈ (t.position p).allowed)
    (h : t.value) : t.outcome f true := by
  induction t with
  | terminal => exact h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih i (fun p => keep (i::p)) hi⟩
  | builder t ih =>
    exact (keep []).mono fun k hk => ih _ (fun p => keep (f k::p)) (hk.mpr h)

theorem realize {A C : Type} {P : A→Prop} {color : A→C} {t : ℕ→LabelledGame A}
    (s : Split P color t) :
    ∃ f : ℕ→ℕ,StrictMono f ∧ Function.Injective (s.observed∘f) ∧
      ∀ n,((t (f n)).score (fiber P color (s.observed (f n)))).outcome f true := by
  classical
  let game (n : ℕ) := (t n).score (fiber P color (s.observed n))
  let master := PairGame.architect game
  let idx := Encodable.encode (α := List ℕ)
  let B (i : ℕ) := (master.position ((Encodable.decode (α := List ℕ) i).getD [])).allowed
  have pick (n b : ℕ) : ∃ x : ℕ,b<x ∧ (game x).value ∧
      (∀ i≤b,s.observed x≠s.observed i) ∧ ∀ i≤n,x∈B i := by
    have big : ∀ᶠ x : ℕ in hyperfilter ℕ,b<x := Nat.hyperfilter_le_atTop (eventually_gt_atTop b)
    have diff : ∀ᶠ x in hyperfilter ℕ,∀ i∈Finset.range (b+1),s.observed x≠s.observed i :=
      (Finset.eventually_all _).mpr fun i _ => s.leaves (s.observed i)
    have ok : ∀ᶠ x in hyperfilter ℕ,∀ i∈Finset.range (n+1),x∈B i :=
      (Finset.eventually_all _).mpr fun i _ => PairGame.allowed_mem _
    obtain ⟨x,⟨⟨hx,hw⟩,hd⟩,hb⟩ := (((big.and s.winning).and diff).and ok).exists
    exact ⟨x,hx,hw,fun i hi => hd i (Finset.mem_range.mpr (by omega)),fun i hi => hb i (Finset.mem_range.mpr (by omega))⟩
  choose next hn hw hd hb using pick
  let f : ℕ→ℕ := Nat.rec (next 0 0) fun k last => next (k+1) last
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun k => hn (k+1) (f k)
  have apart {i j : ℕ} (h : i<j) : s.observed (f i)≠s.observed (f j) := by
    cases j with
    | zero => omega
    | succ j => exact Ne.symm (hd (j+1) (f j) (f i) (mono.monotone (by omega)))
  have keep (p : List ℕ) : ∀ᶠ k in atTop,f k ∈ (master.position p).allowed := by
    filter_upwards [eventually_ge_atTop (idx p+1)] with k hk
    cases k with
    | zero => omega
    | succ k =>
      have ok := hb (k+1) (f k) (idx p) (by omega)
      simpa [f,B,idx] using ok
  refine ⟨f,mono,?_,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with l|e|l
    · exact (apart l eq).elim
    · exact e
    · exact (apart l eq.symm).elim
  · intro n
    apply realizeOn f (game (f n)) (fun p => keep (f n::p))
    cases n with
    | zero => exact hw 0 0
    | succ n => exact hw (n+1) (f n)
end W19DivergingSequence
