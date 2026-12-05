import PoolRules

namespace W386Ordered
open W93Rup W386Sweep

def step (c f : Nat) : Option Nat :=
  let m := free c f
  if m=0 then none else
  let j := m.log2
  if m = 1 <<< j then some (mark f (opp j)) else some f

def Good (p : Nat → Prop) : Option Nat → Prop
  | none => False
  | some f => Compatible p f

theorem step_sound {p : Nat → Prop} (hop : ∀ j, p j → ¬ p (opp j)) {c f : Nat}
    (hc : Holds p c) (hf : Compatible p f) : Good p (step c f) := by
  have cur := free_holds hc hf
  by_cases e : free c f = 0
  · obtain ⟨j,hj,_⟩ := cur
    simp [e] at hj
  · by_cases h : free c f = 1 <<< (free c f).log2
    · exact (show Good p (step c f) from by
        simp only [step,if_neg e,if_pos h,Good]
        exact compatible_mark hf (hop _ (singleton_holds cur h)))
    · simpa only [step,if_neg e,if_neg h,Good] using hf

def block (db : Nat → Nat) (bound : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, f => some f
  | t+1, j, f =>
    if j < bound then
      match step (db j) f with
      | none => none
      | some g => block db bound t (j+1) g
    else some f

theorem block_sound {p : Nat → Prop} (hop : ∀ j, p j → ¬ p (opp j))
    (db : Nat → Nat) (bound : Nat) (earlier : ∀ j, j < bound → Holds p (db j))
    (n j f : Nat) (hf : Compatible p f) : Good p (block db bound n j f) := by
  induction n generalizing j f with
  | zero => exact hf
  | succ n ih =>
    by_cases hj : j < bound
    · have q := step_sound hop (earlier j hj) hf
      cases e : step (db j) f with
      | none => simpa only [block,if_pos hj,e] using (e ▸ q : Good p none)
      | some g =>
        rw [e] at q
        simpa only [block,if_pos hj,e] using ih (j+1) g q
    · simpa only [block,if_neg hj,Good] using hf

def run (db : Nat → Nat) (bound width : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | i::is, f =>
    match block db bound width (width*i) f with
    | none => true
    | some g => run db bound width is g

theorem run_sound {p : Nat → Prop} (hop : ∀ j, p j → ¬ p (opp j))
    (db : Nat → Nat) (bound width : Nat) (earlier : ∀ j, j < bound → Holds p (db j))
    (ids : List Nat) (f : Nat) (hf : Compatible p f) (ok : run db bound width ids f = true) : False := by
  induction ids generalizing f with
  | nil => simp [run] at ok
  | cons i is ih =>
    have q := block_sound hop db bound earlier width (width*i) f hf
    cases e : block db bound width (width*i) f with
    | none => rw [e] at q
              exact q
    | some g =>
      rw [e] at q
      exact ih g q (by simpa only [run,e] using ok)

theorem replay {p : Nat → Prop} (hop : ∀ j, p j → ¬ p (opp j))
    (db : Nat → Nat) (groups : Nat → List Nat) (width n last : Nat)
    (inputs : ∀ j, j < n → Holds p (db j))
    (proof : ∀ i, n ≤ i → i ≤ last → run db i width (groups i) (db i) = true)
    (empty : db last = 0) : False := by
  have all (i : Nat) : i ≤ last → Holds p (db i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases h : i < n
      · exact inputs i h
      · apply Classical.byContradiction
        intro hn
        exact run_sound hop db i width (fun j hj => ih j hj (by omega)) (groups i) (db i)
          (fun j hj hp => hn ⟨j,hj,hp⟩) (proof i (by omega) hi)
  obtain ⟨l,hl,_⟩ := all last (Nat.le_refl _)
  simp [empty] at hl
end W386Ordered
#print axioms W386Ordered.replay
