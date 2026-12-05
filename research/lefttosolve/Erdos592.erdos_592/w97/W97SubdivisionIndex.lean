/- SPDX-License-Identifier: Apache-2.0 -/
import Init

/-! Consecutive natural indices for the branches and bridges of the one-subdivision
of the countably infinite complete graph. Stage n introduces branch n, followed
by its bridges to the earlier branches in increasing order. -/

namespace W97SubdivisionIndex

/-- Number of vertices present before stage n. -/
def start : Nat → Nat
  | 0 => 0
  | n + 1 => start n + (n + 1)

@[simp] theorem start_zero : start 0 = 0 := rfl
theorem start_succ (n : Nat) : start (n+1) = start n + (n+1) := rfl

theorem start_lt_succ (n : Nat) : start n < start (n+1) := by
  rw [start_succ]; omega

theorem start_mono {m n : Nat} (h : m ≤ n) : start m ≤ start n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih => exact Nat.le_trans ih (Nat.le_of_lt (start_lt_succ n))

theorem start_strict {m n : Nat} (h : m < n) : start m < start n :=
  Nat.lt_of_lt_of_le (start_lt_succ m) (start_mono h)

theorem le_start (n : Nat) : n ≤ start n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [start_succ]; omega

theorem start_cofinal (k : Nat) : ∃ n, k < start n :=
  ⟨k+1, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_start (k+1))⟩

inductive Vertex where
  | branch (n : Nat)
  | bridge (n : Nat) (earlier : Fin n)
  deriving DecidableEq, Repr

def stage : Vertex → Nat
  | .branch n | .bridge n _ => n

def offset : Vertex → Nat
  | .branch _ => 0
  | .bridge _ i => i.val + 1

def code (v : Vertex) : Nat := start (stage v) + offset v

@[simp] theorem code_branch (n : Nat) : code (.branch n) = start n := by rfl

@[simp] theorem code_bridge (n : Nat) (i : Fin n) :
    code (.bridge n i) = start n + (i.val + 1) := rfl

theorem code_bounds (v : Vertex) :
    start (stage v) ≤ code v ∧ code v < start (stage v + 1) := by
  cases v with
  | branch n => exact ⟨Nat.le_refl _, start_lt_succ n⟩
  | bridge n i =>
    change start n ≤ start n + (i.val+1) ∧ start n + (i.val+1) < start (n+1)
    rw [start_succ]; have := i.isLt; omega

theorem code_lt_of_stage_lt {v w : Vertex} (h : stage v < stage w) :
    code v < code w :=
  Nat.lt_of_lt_of_le (code_bounds v).2 (Nat.le_trans (start_mono h) (code_bounds w).1)

theorem stage_eq_of_code_eq {v w : Vertex} (h : code v = code w) : stage v = stage w := by
  rcases Nat.lt_trichotomy (stage v) (stage w) with hlt | heq | hgt
  · have := code_lt_of_stage_lt hlt; omega
  · exact heq
  · have := code_lt_of_stage_lt hgt; omega

theorem code_injective {v w : Vertex} (h : code v = code w) : v = w := by
  have hs := stage_eq_of_code_eq h
  cases v with
  | branch n =>
    cases w with
    | branch m => cases hs; rfl
    | bridge m j => change n = m at hs; subst m; simp at h
  | bridge n i =>
    cases w with
    | branch m => change n = m at hs; subst m; simp at h
    | bridge m j =>
      change n = m at hs; subst m
      have hij : i.val = j.val := by simpa using h
      exact congrArg (Vertex.bridge n) (Fin.ext hij)

/-- The part of the old configuration selected by the branch-to-bridge
incidence in stage n. This has the finite domain and codomain needed by
the finite extension lemma. -/
def oldBranch (n : Nat) (i : Fin n) : Fin (start n) :=
  ⟨start i.val, start_strict i.isLt⟩

theorem oldBranch_injective (n : Nat) {i j : Fin n}
    (h : oldBranch n i = oldBranch n j) : i = j := by
  have hs : start i.val = start j.val := congrArg Fin.val h
  apply Fin.ext
  exact congrArg stage (code_injective (v := .branch i.val) (w := .branch j.val) hs)

/-- Classify every index in a single new batch, including the empty family
of bridges in stage zero. -/
theorem batch_cases {n k : Nat} (lo : start n ≤ k) (hi : k < start (n+1)) :
    k = code (.branch n) ∨ ∃ i : Fin n, k = code (.bridge n i) := by
  rw [start_succ] at hi
  by_cases h : k = start n
  · exact Or.inl h
  · have bound : k - start n - 1 < n := by omega
    refine Or.inr ⟨⟨k-start n-1,bound⟩,?_⟩
    rw [code_bridge]; dsimp; omega

theorem before_stage_iff (v : Vertex) (n : Nat) : code v < start n ↔ stage v < n := by
  constructor
  · intro h
    by_cases hs : stage v < n
    · exact hs
    · have := start_mono (Nat.le_of_not_gt hs)
      have := (code_bounds v).1
      omega
  · intro h
    exact Nat.lt_of_lt_of_le (code_bounds v).2 (start_mono h)

theorem covered_before {n k : Nat} (h : k < start n) : ∃ v, code v = k := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases old : k < start n
    · exact ih old
    · rcases batch_cases (Nat.le_of_not_gt old) h with b | ⟨i,b⟩
      · exact ⟨.branch n,b.symm⟩
      · exact ⟨.bridge n i,b.symm⟩

theorem code_surjective (k : Nat) : ∃ v, code v = k := by
  obtain ⟨n,h⟩ := start_cofinal k
  exact covered_before (n := n) h

/-- Move to the next position, rolling over to the next branch at the end
of a batch. -/
def next : Vertex → Vertex
  | .branch n =>
    if h : 0 < n then .bridge n ⟨0,h⟩ else .branch (n+1)
  | .bridge n i =>
    if h : i.val+1 < n then .bridge n ⟨i.val+1,h⟩ else .branch (n+1)

theorem code_next (v : Vertex) : code (next v) = code v + 1 := by
  cases v with
  | branch n =>
    simp only [next]
    split
    · simp
    · simp [start_succ]; omega
  | bridge n i =>
    simp only [next]
    split
    · simp [Nat.add_assoc]
    · simp only [code_branch, start_succ, code_bridge]
      have := i.isLt; omega

/-- Executable inverse for transporting a decidable adjacency predicate
from branches and bridges to natural indices. -/
def decode : Nat → Vertex
  | 0 => .branch 0
  | k + 1 => next (decode k)

@[simp] theorem code_decode (k : Nat) : code (decode k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [decode,code_next,ih]

@[simp] theorem decode_code (v : Vertex) : decode (code v) = v :=
  code_injective (code_decode _)

end W97SubdivisionIndex
