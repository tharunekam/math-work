import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! Soundness of unit-propagation hints for graph clauses. -/
namespace W9061608.GraphResolution

structure Literal where
  var : Nat
  sign : Bool
deriving DecidableEq

abbrev Clause := List Literal

def Literal.flip (l : Literal) : Literal := ⟨l.var,!l.sign⟩

def literal (raw : Nat) : Literal := ⟨raw/2,decide (raw%2 = 0)⟩

def Holds (σ : Nat → Bool) (l : Literal) : Prop := σ l.var = l.sign

def Satisfies (σ : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds σ l

private theorem opposite {σ : Nat → Bool} (l : Literal) (yes : Holds σ l) :
    ¬ Holds σ l.flip := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp_all [Holds,Literal.flip]

private theorem flip_of_not {σ : Nat → Bool} (l : Literal) (no : ¬ Holds σ l) :
    Holds σ l.flip := by
  obtain ⟨i,b⟩ := l
  cases b <;> cases h : σ i <;> simp_all [Holds,Literal.flip]

def residual (trail c : Clause) : Clause :=
  c.filter fun l => decide (l.flip ∉ trail)

private theorem residual_sat {σ : Nat → Bool} {trail c : Clause}
    (sound : ∀ l ∈ trail, Holds σ l) (sat : Satisfies σ c) : Satisfies σ (residual trail c) := by
  obtain ⟨l,member,yes⟩ := sat
  refine ⟨l,List.mem_filter.mpr ⟨member,?_⟩,yes⟩
  exact decide_eq_true (fun bad => opposite l yes (sound _ bad))

def consume (db : Nat → Clause) : List Nat → Clause → Bool
  | [], _ => false
  | j :: rest, trail =>
    match residual trail (db j) with
    | [] => true
    | [l] => consume db rest (l :: trail)
    | _ => false

theorem consume_sound (db : Nat → Clause) (σ : Nat → Bool) (hints : List Nat) :
    ∀ (trail : Clause), (∀ l ∈ trail, Holds σ l) →
      (∀ j ∈ hints, Satisfies σ (db j)) → consume db hints trail = true → False := by
  induction hints with
  | nil => intro trail _ _ checked; simp [consume] at checked
  | cons j rest ih =>
    intro trail sound valid checked
    have current := residual_sat sound (valid j (List.mem_cons_self ..))
    cases shape : residual trail (db j) with
    | nil =>
      rw [shape] at current
      simpa [Satisfies] using current
    | cons l ls =>
      cases ls with
      | nil =>
        rw [shape] at current
        have yes : Holds σ l := by simpa [Satisfies] using current
        refine ih (l :: trail) ?_ (fun k mem => valid k (List.mem_cons_of_mem _ mem)) ?_
        · intro x member
          rcases List.mem_cons.mp member with same | earlier
          · subst x
            exact yes
          · exact sound x earlier
        · simpa only [consume,shape] using checked
      | cons x xs => simp [consume,shape] at checked

def checkRow (db : Nat → Clause) (row : Nat) (hints : List Nat) : Bool :=
  hints.all (fun j => decide (j < row)) && consume db hints ((db row).map Literal.flip)

theorem row_sound {db : Nat → Clause} (σ : Nat → Bool) (i : Nat) (hints : List Nat)
    (earlier : ∀ j < i, Satisfies σ (db j)) (checked : checkRow db i hints = true) :
    Satisfies σ (db i) := by
  classical
  by_contra fail
  obtain ⟨lower,valid⟩ := Bool.and_eq_true_iff.mp checked
  apply consume_sound db σ hints ((db i).map Literal.flip) _ _ valid
  · intro l mem
    obtain ⟨x,found,rfl⟩ := List.mem_map.mp mem
    exact flip_of_not x (fun yes => fail ⟨x,found,yes⟩)
  · intro j mem
    exact earlier j (of_decide_eq_true (List.all_eq_true.mp lower j mem))

def audit (db : Nat → Clause) (hints : Nat → List Nat) (base stop : Nat) : Bool :=
  (List.range (stop+1-base)).all fun k => checkRow db (base+k) (hints (base+k))

theorem refutation (db : Nat → Clause) (hints : Nat → List Nat) (base stop : Nat)
    (empty : db stop = []) (checked : audit db hints base stop = true)
    (σ : Nat → Bool) (initial : ∀ i < base, Satisfies σ (db i)) : False := by
  have rows : ∀ i, i ≤ stop → Satisfies σ (db i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro bound
      by_cases isBase : i < base
      · exact initial i isBase
      · have small : i-base < stop+1-base := by omega
        have chk := List.all_eq_true.mp checked (i-base) (List.mem_range.mpr small)
        have same : base+(i-base) = i := by omega
        rw [same] at chk
        exact row_sound σ i (hints i) (fun j lower => ih j lower (by omega)) chk
  have last := rows stop (Nat.le_refl _)
  rw [empty] at last
  simpa [Satisfies] using last

end W9061608.GraphResolution
