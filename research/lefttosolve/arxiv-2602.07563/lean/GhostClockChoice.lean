import GhostObservedBoard

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostClockChoice
open WastlundExponentialMinimum WastlundAdaptiveRace WastlundGhostBoardRace WastlundGhostWeightedRace
open WastlundGhostObservedBoard WastlundGhostCloneCost

variable {I R C : Type*} [Fintype I] [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def label (p : ℝ × (I → ℝ)) : Option I :=
  (Finset.exists_mem_eq_inf' (s:=Finset.univ) ⟨none,Finset.mem_univ _⟩
    (fun i : Option I => i.elim p.1 p.2)).choose

theorem attained (p : ℝ × (I → ℝ)) : (label p).elim p.1 p.2=firstTime p :=
  (Finset.exists_mem_eq_inf' (s:=Finset.univ) ⟨none,Finset.mem_univ _⟩
    (fun i : Option I => i.elim p.1 p.2)).choose_spec.2.symm

theorem clockLe (p : ℝ × (I → ℝ)) (i : Option I) : firstTime p ≤ i.elim p.1 p.2 :=
  Finset.inf'_le (fun j : Option I => j.elim p.1 p.2) (Finset.mem_univ i)

theorem ghostIff (p : ℝ × (I → ℝ)) (ht : ∀ i,p.1≠p.2 i) :
    label p=none ↔ ∀ i,p.1<p.2 i := by
  constructor
  · intro h i
    have he := attained p
    rw [h] at he
    exact lt_of_le_of_ne (he.trans_le (clockLe p (some i))) (ht i)
  · intro h
    cases q : label p with
    | none => rfl
    | some i =>
      have he := attained p
      rw [q] at he
      exact (not_lt_of_ge (he.trans_le (clockLe p none)) (h i)).elim

def used (U : R → Prop) (G : C → Prop) : R ⊕ C → Prop := Sum.elim U G

def outsideRow (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)
    (v : Board R C) (c : C) : R ⊕ C :=
  if G c then (label ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val)).elim
    (Sum.inl r₀.val) (fun r => Sum.inl r.val)
  else (label ((v c).1, fun r : Outside U => (v c).2 r.val)).elim
    (Sum.inr c) (fun r => Sum.inl r.val)

theorem genuinelyOutside (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (v : Board R C) (c : C) : ¬used U G (outsideRow U G r₀ v c) := by
  unfold outsideRow
  split
  · cases label ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val) with
    | none => exact r₀.property
    | some r => exact r.property
  · rename_i hg
    cases label ((v c).1,fun r : Outside U => (v c).2 r.val) with
    | none => exact hg
    | some r => exact r.property

theorem ordinaryCost (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (r : R) (c : C) :
    cost w x univ B (Sum.inl r) c=w r c := by simp [cost,allowed,WastlundGhostPhysical.physical]

theorem cloneCost (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (j c : C) :
    cost w x univ B (Sum.inr j) c=if j=c then x c else B+1 := by
  by_cases hj : j=c <;> simp [cost,allowed,WastlundGhostPhysical.physical,hj]

theorem priceObserved (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (v : Board R C) (B : ℝ) (c : C) :
    cost (fun r j => (v j).2 r) (fun j => (v j).1) univ B (outsideRow U G r₀ v c) c =
      out U G r₀ (info U G v) c := by
  rw [observeOut]
  unfold outsideRow
  by_cases h : G c
  · simp only [if_pos h]
    let p := ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val)
    have ht := attained p
    cases e : label p with
    | none =>
      rw [e] at ht
      change cost _ _ _ _ ((label p).elim _ _) c=firstTime p
      rw [e,Option.elim_none,ordinaryCost]; exact ht
    | some j =>
      rw [e] at ht
      change cost _ _ _ _ ((label p).elim _ _) c=firstTime p
      rw [e,Option.elim_some,ordinaryCost]; exact ht
  · simp only [if_neg h]
    let p := ((v c).1,fun r : Outside U => (v c).2 r.val)
    have ht := attained p
    cases e : label p with
    | none =>
      rw [e] at ht
      change cost _ _ _ _ ((label p).elim _ _) c=firstTime p
      rw [e,Option.elim_none,cloneCost,if_pos rfl]; exact ht
    | some j =>
      rw [e] at ht
      change cost _ _ _ _ ((label p).elim _ _) c=firstTime p
      rw [e,Option.elim_some,ordinaryCost]; exact ht

theorem cheapest (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (v : Board R C) (B : ℝ) (bound : ∀ c,out U G r₀ (info U G v) c≤B)
    (c : C) (y : R ⊕ C) (hy : ¬used U G y) :
    out U G r₀ (info U G v) c ≤ cost (fun r j => (v j).2 r) (fun j => (v j).1) univ B y c := by
  cases y with
  | inl r =>
    rw [ordinaryCost,observeOut]
    by_cases g : G c
    · rw [if_pos g]
      exact clockLe _ (some (⟨r,hy⟩ : Outside U))
    · rw [if_neg g]
      exact clockLe _ (some (⟨r,hy⟩ : Outside U))
  | inr j =>
    rw [cloneCost]
    by_cases eq : j=c
    · subst j
      rw [if_pos rfl,observeOut,if_neg hy]
      exact clockLe _ none
    · rw [if_neg eq]
      linarith [bound c]

end WastlundGhostClockChoice
