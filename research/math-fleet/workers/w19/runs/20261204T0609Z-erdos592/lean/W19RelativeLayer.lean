/- SPDX-License-Identifier: Apache-2.0
A uniform large-family budget composes through a rank-controlled tree;
every returned physical word is computed solely from its actual leaf.
-/
import W19RelativeBounds
import W19TreeBottom
namespace W19RelativeLayer
open Ordinal Set W19RelativeTree W19RelativeFreedom W19MarkedForest W19FreedomProgram
open W19BoundedFreedom W19ShortlexFreedom W19FourLevelExtraction W19FreedomBounds W19SuffixAlphabet

def pack {A : Type} : (xs : List A) → Tuple A xs.length
  | [] => PUnit.unit
  | x::xs => toLex (x,pack xs)
def word {A : Type} (xs : List A) : Word A := ⟨xs.length,pack xs⟩
theorem children_word {A : Type} (xs : List A) : children (word xs)=xs := by
  change tupleList xs.length (pack xs)=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

def pull {A B : Type} {h : ℕ} (m : Model h B) (e : A → B) : Model h A where
  raw x := m.raw (e x)
  paint x := m.paint (e x)
  filler x := m.filler (e x)
  faithful := by intro x ts sh h; exact m.faithful h

def budget {A B : Type} [LinearOrder A] [WellFoundedLT A] {h : ℕ}
    (m : Model h B) (e : A → B) (θ : Ordinal.{0}) : Prop :=
  ∀ (sh : Shape h), Proper 7 h sh → ∀ S : Set A, θ ≤ typeLT S → Builds (pull m e) S sh

def encode {A B : Type} (e : A → B) (t : Tree A) (x : Leaf t) : Word B :=
  word ((symbols t x).map e)

theorem step {A B : Type} [LinearOrder A] [WellFoundedLT A] {h : ℕ}
    (m : Model h B) (e : A → B) (a b : Ordinal.{0}) (hA : typeLT A=ω^a)
    (ha : 1<ω^a) (hb : ω<ω^b) (hba : ω^b<ω^a) (hm : IsPrincipal (·*·) (ω^a))
    (prev : budget m e (ω^b)) (t : Tree A) (r : Ordinal.{0}) (fit : Fits t r)
    (bound : (ω^b)^(2*r) ≤ ω^a) :
    budget (wordModel m) (encode e t) ((ω^a)^(10 : ℕ)) := by
  intro sh good S large
  rcases sh with _ | ⟨c,cs⟩
  · exact (good.1 rfl).elim
  · have hc : cs.length+1 < 7 := good.2.1
    have hl : (ω^a)^(cs.length+2) ≤ typeLT S :=
      (natPow_lt_natPow ha (by omega : cs.length+2 < 10)).le.trans large
    have free := W19RelativeBounds.free_of_large a b hA ha hb hba hm t r fit bound _ S hl
    obtain ⟨p,hp⟩ := program_of_free (pull m e) _ t (c::cs) S free
      (fun d hd J hj => prev d (good.2.2 d hd) J hj)
    refine ⟨p,?_⟩
    intro ts w hw
    refine ⟨c::cs,?_,rfl⟩
    change Forest m (children (word ((symbols t w.1).map e))) ts (c::cs)
    rw [children_word]
    exact forest_map e (fun _ _ _ hx => hx) (hp _ _ hw)

theorem initial (p : Ordinal.{0}) (hc : p.card ≤ Cardinal.aleph0) :
    ∃ e : W19SuffixBudget.Input p → W1, budget m1 e ((ω : Ordinal.{0})^(10 : ℕ)) := by
  obtain ⟨e,he⟩ := W19TreeBottom.exists_bottom p hc
  refine ⟨e,?_⟩
  intro sh good S hs
  rcases sh with _|⟨c,cs⟩
  · exact (good.1 rfl).elim
  · have hc : cs.length+1 < 7 := good.2.1
    apply he S c cs
    rw [Ordinal.opow_natCast]
    exact (natPow_lt_natPow Ordinal.one_lt_omega0 (by omega : cs.length+1<10)).le.trans hs
end W19RelativeLayer
