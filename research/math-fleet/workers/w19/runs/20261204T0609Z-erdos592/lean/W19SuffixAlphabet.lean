/-
SPDX-License-Identifier: Apache-2.0
Extraction over an encoded countable alphabet. The encoding need not
preserve the order on individual letters: only the unbounded natural
availability of fresh choices and the complete painted trace are used.
-/
import W19FixedLengthPrograms

namespace W19SuffixAlphabet
open Ordinal Set W19FreedomProgram W19BoundedFreedom W19ShortlexFreedom W19MarkedForest
open W19FourLevelExtraction

def atom {X : Type} (c : X → ℕ) : Model 0 X where
  raw x := [c x]
  paint x ts sh := leafModel.paint (c x) ts sh
  filler x := leafModel.filler (c x)
  faithful := by intro x ts sh h; exact leafModel.faithful h

theorem builds_atom {X : Type} [LinearOrder X] [WellFoundedLT X] (c : X → ℕ)
    (hc : Function.Injective c) (J : Set X) (hJ : ω ≤ typeLT J) (d : Shape 0) :
    Builds (atom c) J d := by
  classical
  cases d
  have hj : J.Infinite := by
    intro hf
    have h := hf.lt_aleph0
    rw [← Ordinal.card_type ((· < ·) : J → J → Prop)] at h
    exact (not_le_of_gt (Ordinal.card_lt_aleph0.mp h)) hJ
  have hI : (c '' J).Infinite := hj.image hc.injOn
  have go (b : ℕ) : ∃ x ∈ J, b < c x := by
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := hI.exists_gt b
    exact ⟨x,hx,h⟩
  choose x hx large using go
  let p : Program J 1 := .ask [] (fun b => ⟨c (x b),large b⟩) (fun b => .done [] ⟨x b,hx b⟩)
  refine ⟨p,?_⟩
  intro ts r hr
  dsimp only [p] at hr
  cases hr with
  | ask b h => cases h; rfl

def tupleMap {X Y : Type} (f : X → Y) : (n : ℕ) → Tuple X n → Tuple Y n
  | 0, _ => PUnit.unit
  | n+1, p => toLex (f (ofLex p).1,tupleMap f n (ofLex p).2)

def wordMap {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  ⟨w.len,tupleMap f w.len w.letters⟩

theorem tupleList_map {X Y : Type} (f : X → Y) (n : ℕ) (p : Tuple X n) :
    tupleList n (tupleMap f n p) = (tupleList n p).map f := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons _) (ih (ofLex p).2)

theorem children_map {X Y : Type} (f : X → Y) (w : Word X) :
    children (wordMap f w) = (children w).map f := tupleList_map f _ _

theorem forest_map {X Y : Type} {h} {m : Model h X} {n : Model h Y} (f : X → Y)
    (hf : ∀ x ts sh, m.paint x ts sh → n.paint (f x) ts sh) {xs ts sh}
    (hp : Forest m xs ts sh) : Forest n (xs.map f) ts sh := by
  induction hp with
  | nil => exact .nil
  | skip p _ ih => exact .skip (hf _ _ _ p) ih
  | mark p _ ih => exact .mark (hf _ _ _ p) ih

theorem word_paint_map {X Y : Type} {h} {m : Model h X} {n : Model h Y} (f : X → Y)
    (hf : ∀ x ts sh, m.paint x ts sh → n.paint (f x) ts sh)
    (w : Word X) (ts : List Token) (sh : Option (Shape (h+1)))
    (hp : (wordModel m).paint w ts sh) : (wordModel n).paint (wordMap f w) ts sh := by
  obtain ⟨fs,p,hfs⟩ := hp
  refine ⟨fs,?_,hfs⟩
  rw [children_map]
  exact forest_map f hf p

abbrev Tower1 (X : Type) := Word X
abbrev Tower2 (X : Type) := Word (Tower1 X)
abbrev Tower3 (X : Type) := Word (Tower2 X)
abbrev Tower4 (X : Type) := Word (Tower3 X)
abbrev fourModel {X : Type} (c : X → ℕ) := wordModel (wordModel (wordModel (wordModel (atom c))))
abbrev encode {X : Type} (c : X → ℕ) : Tower4 X → W4 :=
  wordMap (wordMap (wordMap (wordMap c)))

theorem encode_length {X : Type} (c : X → ℕ) (w : Tower4 X) : (encode c w).len = w.len := rfl

theorem encode_paint {X : Type} (c : X → ℕ) (w : Tower4 X) (ts sh)
    (hp : (fourModel c).paint w ts sh) : m4.paint (encode c w) ts sh :=
  word_paint_map _ (word_paint_map _ (word_paint_map _
    (word_paint_map c (fun _ _ _ h => h)))) w ts sh hp

/-- A fixed-length causal program on a genuine source family produces the
same program spec in its coordinatewise image. The image has no rank hypothesis. -/
theorem seed_image {X : Type} (c : X → ℕ) (S : Set (Tower4 X)) (b : ℕ) (sh : Shape 4)
    (p : Program S (weight 4 sh))
    (hp : ∀ ts r, p.Runs ts r → r.1.len = b ∧ (fourModel c).paint r.1 ts (some sh)) :
    ∃ q : Program (encode c '' S) (weight 4 sh),
      W19FixedLengthPrograms.SeedSpec (encode c '' S) b sh q := by
  let f : S → encode c '' S := fun x => ⟨encode c x.1,Set.mem_image_of_mem _ x.2⟩
  refine ⟨p.map f,?_⟩
  intro ts r hr
  obtain ⟨x,hx,rfl⟩ := Program.runs_map hr
  obtain ⟨hlen,paint⟩ := hp _ _ hx
  exact ⟨hlen,encode_paint c _ _ _ paint⟩

end W19SuffixAlphabet
