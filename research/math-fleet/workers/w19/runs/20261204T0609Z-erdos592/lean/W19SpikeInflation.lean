/- SPDX-License-Identifier: Apache-2.0 -/
import W19HeightConstraints

namespace W19SpikeInflation
open W19HeightConstraints
universe u v w
variable {I : Type u} {V : Type v} {J : Type w}

/-- Fixed intervals receive their prescribed X height. The other intervals carry the
index of their common Y height, potentially in different owners' streams. -/
def target (tag : I → Option J) (fixed : I → ℕ) (Y : J → ℕ) (i : I) : ℕ :=
  (tag i).elim (fixed i) Y

def spike [DecidableEq J] (K : ℕ) (j k : J) : ℕ := if k=j then K else 1

def CanRaise (sets : I → Finset V) (height : I → ℕ) (old : V → ℕ) (K : ℕ) : Prop :=
  ∃ gap : V → ℕ, (∀ x,old x≤gap x ∧ gap x≤K) ∧ Realizes sets height gap

/-- A universal reweighting on fixed marked spans is equivalent to the single maximal
spike tests on those very same spans. Every output physical gap can increase monotonically. -/
theorem all_iff_spikes [DecidableEq J] (sets : I → Finset V) (tag : I → Option J)
    (fixed : I → ℕ) (old : V → ℕ) (K : ℕ) (hK : 1≤K)
    (fixedBound : ∀ i,fixed i≤K) (oldBound : ∀ x,old x≤K)
    (flat : Realizes sets (target tag fixed (fun _ => 1)) old) :
    (∀ Y : J → ℕ,(∀ j,1≤Y j ∧ Y j≤K) → CanRaise sets (target tag fixed Y) old K) ↔
    (∀ j : J,CanRaise sets (target tag fixed (spike K j)) old K) := by
  constructor
  · intro all j
    apply all
    intro k
    by_cases h : k=j <;> simp [spike,h,hK]
  · intro singles Y bounds
    let baseline := target tag fixed (fun _ => 1)
    let goal := target tag fixed Y
    have up : ∀ i,baseline i≤goal i := by
      intro i
      cases h : tag i with
      | none => simp [baseline,goal,target,h]
      | some j => simpa [baseline,goal,target,h] using (bounds j).1
    have bound : ∀ i,goal i≤K := by
      intro i
      cases h : tag i with
      | none => simpa [goal,target,h] using fixedBound i
      | some j => simpa [goal,target,h] using (bounds j).2
    have eligible : Criterion sets goal := by
      intro i
      cases hi : tag i with
      | none =>
        obtain ⟨x,xi,eq⟩ := (flat i).2
        refine ⟨x,xi,fun a xa => ?_⟩
        have e : goal i=old x := by simpa [goal,target,hi] using eq.symm
        rw [e]
        exact ((flat a).1 x xa).trans (up a)
      | some j =>
        obtain ⟨g,_,ok⟩ := singles j
        obtain ⟨x,xi,eq⟩ := (ok i).2
        have top : g x=K := by simpa [target,hi,spike] using eq
        refine ⟨x,xi,fun a xa => ?_⟩
        have le := (ok a).1 x xa
        rw [top] at le
        cases ha : tag a with
        | none =>
          have kf : K≤fixed a := by simpa [target,ha] using le
          simpa [goal,target,hi,ha] using (bounds j).2.trans kf
        | some m =>
          by_cases e : m=j
          · simp [goal,target,hi,ha,e]
          · have one : K≤1 := by simpa [target,ha,spike,e] using le
            simpa [goal,target,hi,ha] using (bounds j).2.trans (one.trans (bounds m).1)
    let c := candidate sets goal
    have cr : Realizes sets goal c := candidate_realizes sets goal eligible
    refine ⟨fun x=>max (old x) (c x),fun x=>⟨le_max_left ..,max_le (oldBound x)
      (candidate_le_bound sets goal K bound x)⟩,?_⟩
    intro i
    refine ⟨fun x hx => max_le (((flat i).1 x hx).trans (up i)) ((cr i).1 x hx),?_⟩
    obtain ⟨x,hx,eq⟩ := (cr i).2
    refine ⟨x,hx,?_⟩
    change max (old x) (c x)=goal i
    rw [eq,max_eq_right (((flat i).1 x hx).trans (up i))]

/-- When a Y span lies within a fixed X span, its new maximum cannot exceed X. -/
theorem nested_obstruction (sets : I → Finset V) (h : I → ℕ) {i j : I}
    (sub : sets i⊆sets j) (lt : h j<h i) : ¬∃ g,Realizes sets h g := by
  rintro ⟨g,ok⟩
  obtain ⟨x,xi,eq⟩ := (ok i).2
  exact (Nat.not_le_of_gt lt) (eq ▸ (ok j).1 x (sub xi))

end W19SpikeInflation
