module

prelude
public import Init.Data.List.Lemmas
public import Init.Data.List.Pairwise
public import Init.Omega
import Init.RCases

@[expose] public section

namespace A154258.GreedyMatching

abbrev Edge := Nat × Nat

def Compatible (a b : Edge) : Prop := a.1 ≠ b.1 ∧ a.2 ≠ b.2

instance (a b : Edge) : Decidable (Compatible a b) := by
  unfold Compatible
  infer_instance

def compatibleWith (a : Edge) (xs : List Edge) : Bool :=
  xs.all (fun b => decide (Compatible a b))

def greedy : List Edge → List Edge
  | [] => []
  | a :: xs =>
    let m := greedy xs
    if compatibleWith a m then a :: m else m

theorem compatibleWith_iff {a : Edge} {xs : List Edge} :
    compatibleWith a xs = true ↔ ∀ b ∈ xs, Compatible a b := by
  simp [compatibleWith]

theorem greedy_pairwise (xs : List Edge) : (greedy xs).Pairwise Compatible := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    simp only [greedy]
    split
    next h => exact .cons (compatibleWith_iff.mp h) ih
    next => exact ih

theorem greedy_mem_source {e : Edge} (xs : List Edge) (he : e ∈ greedy xs) :
    e ∈ xs := by
  induction xs with
  | nil => exact he
  | cons a xs ih =>
    simp only [greedy] at he
    split at he
    next =>
      rcases List.mem_cons.mp he with rfl | h
      · exact .head _
      · exact .tail _ (ih h)
    next => exact .tail _ (ih he)

def Meets (a b : Edge) : Prop := a.1 = b.1 ∨ a.2 = b.2

theorem incompatible_meets {a b : Edge} (h : ¬ Compatible a b) : Meets a b := by
  cases Classical.em (a.1 = b.1) with
  | inl hs => exact Or.inl hs
  | inr hs => exact Or.inr (Classical.byContradiction fun ht => h ⟨hs, ht⟩)

/-- Every source edge is incident to an endpoint of a selected edge. -/
theorem greedy_covers (xs : List Edge) (e : Edge) (he : e ∈ xs) :
    ∃ f ∈ greedy xs, Meets e f := by
  induction xs with
  | nil => cases he
  | cons a xs ih =>
    simp only [greedy]
    split
    next h =>
      rcases List.mem_cons.mp he with rfl | hmem
      · exact ⟨_, .head _, Or.inl rfl⟩
      · obtain ⟨f, hf, hmeet⟩ := ih hmem
        exact ⟨f, .tail _ hf, hmeet⟩
    next h =>
      rcases List.mem_cons.mp he with rfl | hmem
      · apply Classical.byContradiction
        intro none
        apply h
        apply compatibleWith_iff.mpr
        intro f hf
        apply Classical.byContradiction
        exact fun nh => none ⟨f, hf, incompatible_meets nh⟩
      · exact ih hmem

/-- Add the nonnegative weights of a finite list with repetitions. -/
def total {α : Type} (weight : α → Nat) : List α → Nat
  | [] => 0
  | a :: xs => weight a + total weight xs

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]; omega

theorem total_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    exact Nat.add_le_add (h a (.head _)) (ih fun x hx => h x (.tail _ hx))

theorem total_exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total (fun x => total (f x) ys) xs =
      total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    simp only [total]
    induction ys with
    | nil => rfl
    | cons _ _ ih => simpa only [total, Nat.zero_add] using ih
  | cons a xs ih => simp only [total, total_add, ih]

def incidence (e f : Edge) : Nat :=
  (if e.1 = f.1 then 1 else 0) + (if e.2 = f.2 then 1 else 0)

theorem incidence_pos {e f : Edge} (h : Meets e f) : 1 ≤ incidence e f := by
  rcases h with hs | ht
  · simp only [incidence, if_pos hs]; omega
  · simp only [incidence, if_pos ht]; omega

theorem term_le_total {α : Type} (w : α → Nat) (e : α) (xs : List α) (he : e ∈ xs) :
    w e ≤ total w xs := by
  induction xs with
  | nil => cases he
  | cons a xs ih =>
    rcases List.mem_cons.mp he with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem total_one {α : Type} (xs : List α) : total (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total, List.length_cons, ih]; omega

/-- The sum of both endpoint degrees over a greedy matching bounds every edge,
even for input lists that repeat edges. -/
theorem edge_count_le_matched_degrees (xs : List Edge) :
    xs.length ≤ total (fun f => total (fun e => incidence e f) xs) (greedy xs) := by
  rw [← total_exchange xs (greedy xs) incidence, ← total_one xs]
  apply total_mono
  intro e he
  obtain ⟨f, hf, hmeet⟩ := greedy_covers xs e he
  exact Nat.le_trans (incidence_pos hmeet) (term_le_total (incidence e) f (greedy xs) hf)


end A154258.GreedyMatching

#print axioms A154258.GreedyMatching.greedy_pairwise
#print axioms A154258.GreedyMatching.greedy_mem_source
#print axioms A154258.GreedyMatching.greedy_covers
#print axioms A154258.GreedyMatching.edge_count_le_matched_degrees
