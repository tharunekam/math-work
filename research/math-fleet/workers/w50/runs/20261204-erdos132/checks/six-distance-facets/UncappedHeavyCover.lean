module
prelude
public import Init.Data.Bool
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Range
public import Init.Data.Nat.Bitwise.Basic
public import Init.Omega
public import Init.Tactics
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos132.UncappedHeavyCover

structure Cylinder where
  mask : Nat
  word : Nat
inductive Tree where
  | rule (index : Nat) : Tree
  | except (raw : Nat) : Tree
  | split (position : Nat) (a b c d : Tree) : Tree

def digit (word i : Nat) := word / 5^i % 5
def without (h j : Nat) := if j<h then j else j+1
def assign (x : Nat → Nat) (i v j : Nat) := if i=j then v else x j
def allSeven (p : Nat → Bool) := (List.range 7).all p
def initial (h mask i : Nat) := if mask.testBit i then h else 5
def Fits (h : Nat) (x : Nat → Nat) (f : Nat → Fin 5) : Prop :=
  ∀ i, i<7 → if x i=5 then (f i).val≠h else (f i).val=x i
def Cylinder.matches (r : Cylinder) (f : Nat → Fin 5) : Prop :=
  ∀ i, i<7 → r.mask.testBit i=true → (f i).val=digit r.word i
def Exact (f : Nat → Fin 5) (raw : Nat) : Prop :=
  ∀ i, i<7 → (f i).val=digit raw i

def check (book : Nat → Option Cylinder) (allowed : List Nat) (h : Nat) (x : Nat → Nat) : Tree → Bool
  | .rule id => match book id with
    | none => false
    | some r => allSeven fun i => !r.mask.testBit i || decide (x i=digit r.word i)
  | .except raw => decide (raw∈allowed) && allSeven fun i => decide (x i=digit raw i)
  | .split i a b c d => decide (i<7 ∧ x i=5) &&
      (check book allowed h (assign x i (without h 0)) a &&
      (check book allowed h (assign x i (without h 1)) b &&
      (check book allowed h (assign x i (without h 2)) c &&
       check book allowed h (assign x i (without h 3)) d)))

theorem covers_four {v h : Nat} (hv : v<5) (hh : h<5) (hne : v≠h) :
    v=without h 0 ∨ v=without h 1 ∨ v=without h 2 ∨ v=without h 3 := by
  unfold without
  split <;> split <;> split <;> split <;> omega

theorem assigned {h : Nat} {x : Nat→Nat} {f : Nat→Fin 5} (fits : Fits h x f)
    (i v : Nat) (iv : (f i).val=v) : Fits h (assign x i v) f := by
  intro j hj
  rcases Decidable.em (i=j) with eq|eq
  · subst j
    have small : v≠5 := by have := (f i).isLt; omega
    simpa [assign,small] using iv
  · simpa only [assign,if_neg eq] using fits j hj

theorem read_fixed {h : Nat} {x : Nat→Nat} {f : Nat→Fin 5} (fits : Fits h x f)
    {i word : Nat} (hi : i<7) (atSlot : x i=digit word i) : (f i).val=digit word i := by
  have small : digit word i<5 := Nat.mod_lt _ (by decide)
  have full : x i≠5 := by omega
  have got:=fits i hi
  rw [if_neg full] at got
  exact got.trans atSlot

theorem sound (book : Nat→Option Cylinder) (allowed : List Nat) (h : Nat) (small : h<5)
    (t : Tree) (x : Nat→Nat) (f : Nat→Fin 5) (fits : Fits h x f)
    (green : check book allowed h x t=true) :
    (∃ id r, book id=some r ∧ r.matches f) ∨ ∃ raw∈allowed, Exact f raw := by
  induction t generalizing x with
  | rule id =>
    cases found : book id with
    | none => simp [check,found] at green
    | some r =>
      left
      refine ⟨id,r,found,fun i hi selected=>?_⟩
      simp only [check,found] at green
      have ok:=List.all_eq_true.mp green i (List.mem_range.mpr hi)
      simp only [selected,Bool.not_true,Bool.false_or] at ok
      exact read_fixed fits hi (of_decide_eq_true ok)
  | except raw =>
    right
    obtain ⟨present,slots⟩:=Bool.and_eq_true_iff.mp green
    refine ⟨raw,of_decide_eq_true present,fun i hi=>?_⟩
    exact read_fixed fits hi (of_decide_eq_true (List.all_eq_true.mp slots i (List.mem_range.mpr hi)))
  | split i a b c d ia ib ic id =>
    obtain ⟨wild,r1⟩:=Bool.and_eq_true_iff.mp green
    obtain ⟨ga,r2⟩:=Bool.and_eq_true_iff.mp r1
    obtain ⟨gb,r3⟩:=Bool.and_eq_true_iff.mp r2
    obtain ⟨gc,gd⟩:=Bool.and_eq_true_iff.mp r3
    obtain ⟨hi,fresh⟩:=of_decide_eq_true wild
    have ne:=fits i hi
    rw [if_pos fresh] at ne
    rcases covers_four (f i).isLt small ne with a|b|c|d
    · exact ia _ (assigned fits i _ a) ga
    · exact ib _ (assigned fits i _ b) gb
    · exact ic _ (assigned fits i _ c) gc
    · exact id _ (assigned fits i _ d) gd

theorem physical (book : Nat→Option Cylinder) (allowed : List Nat) (h : Nat) (small : h<5)
    (t : Tree) (x : Nat→Nat) (f : Nat→Fin 5) (fits : Fits h x f)
    (green : check book allowed h x t=true) (forbidden : ∀ id r, book id=some r → ¬r.matches f) :
    ∃ raw∈allowed, Exact f raw := by
  rcases sound book allowed h small t x f fits green with ⟨id,r,found,bad⟩|hit
  · exact False.elim (forbidden id r found bad)
  · exact hit

end Erdos132.UncappedHeavyCover
#print axioms Erdos132.UncappedHeavyCover.physical

end
