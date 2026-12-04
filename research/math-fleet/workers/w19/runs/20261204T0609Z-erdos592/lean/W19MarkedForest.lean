/-
SPDX-License-Identifier: Apache-2.0

Compositional semantics of a physically complete annotated leaf stream.
Unmarked children are removed only from the *marked skeleton*, not from
the emitted trace or the original shortlex word. This provides the
membership/LCA interface for the finite-height extraction construction.
-/
import W19FreedomProgram
import W19ShortlexFreedom

namespace W19MarkedForest
open Ordinal W19FreedomProgram W19BoundedFreedom W19ShortlexFreedom

abbrev Shape : ℕ → Type
  | 0 => PUnit
  | h+1 => List (Shape h)

def weight : (h : ℕ) → Shape h → ℕ
  | 0, _ => 1
  | h+1, cs => (cs.map (weight h)).sum

structure Model (h : ℕ) (A : Type) where
  raw : A → List ℕ
  paint : A → List Token → Option (Shape h) → Prop
  filler (x : A) : paint x (plain (raw x)) none
  faithful {x ts sh} : paint x ts sh → ts.map Prod.fst = raw x

/-- The exact interpretation of a single marked or unmarked natural. -/
def leafModel : Model 0 ℕ where
  raw x := [x]
  paint x ts sh := ts = [(x,sh.isSome)]
  filler _ := rfl
  faithful := by intro x ts sh h; rw [h]; rfl

def tupleList {A : Type} : (n : ℕ) → Tuple A n → List A
  | 0, _ => []
  | n+1, p => (ofLex p).1 :: tupleList n (ofLex p).2

def children {A : Type} (w : Word A) : List A := tupleList w.len w.letters

/-- Physically emitted traces concatenate in the order of the actual
word's children; only child shapes with marks enter the selected tree. -/
inductive Forest {h : ℕ} {A : Type} (m : Model h A) : List A → List Token → List (Shape h) → Prop
  | nil : Forest m [] [] []
  | skip {x xs us vs fs} : m.paint x us none → Forest m xs vs fs →
      Forest m (x::xs) (us++vs) fs
  | mark {x xs us vs sh fs} : m.paint x us (some sh) → Forest m xs vs fs →
      Forest m (x::xs) (us++vs) (sh::fs)

theorem forest_filler {h A} (m : Model h A) (xs : List A) :
    Forest m xs (plain (xs.flatMap m.raw)) [] := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.flatMap_cons,plain_append]
    exact .skip (m.filler x) ih

theorem forest_faithful {h A} {m : Model h A} {xs ts fs} (hp : Forest m xs ts fs) :
    ts.map Prod.fst = xs.flatMap m.raw := by
  induction hp with
  | nil => rfl
  | skip h _ ih | mark h _ ih => simp only [List.map_append,List.flatMap_cons,m.faithful h,ih]

def collapse {X : Type} : List X → Option (List X)
  | [] => none
  | x::xs => some (x::xs)

def wordModel {h A} (m : Model h A) : Model (h+1) (Word A) where
  raw w := (children w).flatMap m.raw
  paint w ts sh := ∃ fs, Forest m (children w) ts fs ∧ collapse fs = sh
  filler x := ⟨[],forest_filler m _,rfl⟩
  faithful := by rintro _ _ _ ⟨fs,hf,_⟩; exact forest_faithful hf

/-- Every possible sequence of online fresh choices returns a member of
S, with all filler leaves and precisely the designated shape. -/
def Builds {h A} (m : Model h A) (S : Set A) (sh : Shape h) : Prop :=
  ∃ p : Program S (weight h sh), ∀ ts r, p.Runs ts r → m.paint r.1 ts (some sh)

/-- The corresponding intermediate statement at fixed tuple length. -/
def BuildsForest {h A} (m : Model h A) {n : ℕ} (S : Set (Tuple A n)) (fs : List (Shape h)) : Prop :=
  ∃ p : Program S ((fs.map (weight h)).sum), ∀ ts r, p.Runs ts r →
    Forest m (tupleList n r.1) ts fs

/-- A set of natural choices of full omega type can reply above *any*
externally fixed bound at the time of selection. -/
theorem builds_leaf (J : Set ℕ) (hJ : Ordinal.omega0 ≤ typeLT J) :
    Builds leafModel J PUnit.unit := by
  classical
  have hj : J.Infinite := by
    intro hf
    have hc := hf.lt_aleph0
    rw [← Ordinal.card_type ((· < ·) : J → J → Prop)] at hc
    exact (not_le_of_gt (Ordinal.card_lt_aleph0.mp hc)) hJ
  have go (b : ℕ) : ∃ x ∈ J, b < x := hj.exists_gt b
  choose fresh mem large using go
  let p : Program J 1 := .ask [] (fun b => ⟨fresh b,large b⟩)
    (fun b => .done [] ⟨fresh b,mem b⟩)
  refine ⟨p,?_⟩
  intro ts r hr
  dsimp only [p] at hr
  cases hr with
  | ask b h => cases h; rfl

end W19MarkedForest
