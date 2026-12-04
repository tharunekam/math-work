/-
Decode all marked child quotas from the actual Architect history at fixed
height. Leaf values, unmarked filler arities, and numeric marked indices are
not needed to recover the ordered skeleton or its adjacent LCA-height word.
-/
import W19ControlShape
namespace W19ShapeCodec
open W19CursorTransfer W19MarkedCuts W19ControlShape

def countEvent : Event → Option ℕ
  | .architect n => some n
  | _ => none

def counts : (d : ℕ) → Shape d → List ℕ
  | 0,_ => []
  | d+1,xs => (xs.length-1) :: xs.flatMap (counts d)

def parseMany {A : Type} (p : List ℕ → Option (A × List ℕ)) :
    ℕ → List ℕ → Option (List A × List ℕ)
  | 0,ns => some ([],ns)
  | k+1,ns => do
    let (a,rem) ← p ns
    let (xs,tail) ← parseMany p k rem
    pure (a::xs,tail)

def parse : (d : ℕ) → List ℕ → Option (Shape d × List ℕ)
  | 0,ns => some (PUnit.unit,ns)
  | _d+1,[] => none
  | d+1,n::ns => parseMany (parse d) (n+1) ns

def parseRoot (d : ℕ) : List ℕ → Option (List (Shape d) × List ℕ)
  | [] => none
  | n::ns => parseMany (parse d) n ns

private theorem manySpec {A : Type} (p : List ℕ → Option (A × List ℕ)) (enc : A → List ℕ)
    (xs : List A) (hp : ∀ x ∈ xs, ∀ tail, p (enc x ++ tail) = some (x,tail)) (tail : List ℕ) :
    parseMany p xs.length (xs.flatMap enc ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,parseMany]
    rw [hp x List.mem_cons_self _]
    simp [ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))]

theorem parse_counts (d : ℕ) (sh : Shape d) (good : NonemptyNodes d sh) (tail : List ℕ) :
    parse d (counts d sh ++ tail) = some (sh,tail) := by
  induction d generalizing tail with
  | zero => cases sh; rfl
  | succ d ih =>
    change parseMany (parse d) (sh.length-1+1) (sh.flatMap (counts d) ++ tail) = _
    have h0 := List.length_pos_iff.mpr good.1
    rw [show sh.length-1+1 = sh.length by omega]
    exact manySpec (parse d) (counts d) sh (fun x hx t => ih x (good.2 x hx) t) tail

theorem parseRoot_counts (d : ℕ) (xs : List (Shape d)) (g : ∀ x ∈ xs, NonemptyNodes d x)
    (tail : List ℕ) :
    parseRoot d (xs.length :: xs.flatMap (counts d) ++ tail) = some (xs,tail) :=
  manySpec (parse d) (counts d) xs (fun x hx t => parse_counts d x (g x hx) t) tail

theorem code_counts (d : ℕ) (sh : Shape d) : (code d sh).filterMap countEvent = counts d sh := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change List (Shape d) at sh
    change (sh.length-1) :: (sh.flatMap (code d)).filterMap countEvent = _
    rw [List.filterMap_flatMap]
    simp only [ih,counts]

private theorem forgetBuilder (s : List Event) :
    (s.filter keepControl).filterMap countEvent = s.filterMap countEvent := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    cases e with
    | architect n => exact congrArg (List.cons n) ih
    | builder => exact ih
    | cut => exact ih

/-- One genuine increasing root play determines a unique marked skeleton
using only its sequence of Architect numbers; no bounded-cut hypothesis. -/
theorem decodeActualRoot (d : ℕ) {s : List Event} {x : Value (d+1)}
    (hr : Reads (root d) s x) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ sh : List (Shape d), (∀ u ∈ sh, NonemptyNodes d u) ∧
      parseRoot d (s.filterMap countEvent) = some (sh,[]) ∧
      s.filter keepControl = .architect sh.length :: sh.flatMap (code d) := by
  obtain ⟨sh,g,codeEq⟩ := actualRootControl d hr hs
  have h := congrArg (List.filterMap countEvent) codeEq
  rw [forgetBuilder] at h
  have countEq : s.filterMap countEvent = sh.length :: sh.flatMap (counts d) := by
    change _ = sh.length :: (sh.flatMap (code d)).filterMap countEvent at h
    simpa only [List.filterMap_flatMap,code_counts] using h
  refine ⟨sh,g,?_,codeEq⟩
  rw [countEq]
  simpa using parseRoot_counts d sh g []

/-- In preorder, consecutive nonempty child groups are separated by exactly
a parent-height crossing. The list excludes distances to unmarked fillers. -/
def joinHeights (level : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | [xs] => xs
  | xs::y::ys => xs ++ level :: joinHeights level (y::ys)

def gaps : (d : ℕ) → Shape d → List ℕ
  | 0,_ => []
  | d+1,xs => joinHeights (d+1) (xs.map (gaps d))

def rootGaps (d : ℕ) (ns : List ℕ) : Option (List ℕ) := do
  let (sh,rest) ← parseRoot d ns
  if rest.isEmpty then return gaps (d+1) sh else none

theorem rootGaps_correct (d : ℕ) {s : List Event} {x : Value (d+1)}
    (hr : Reads (root d) s x) (hs : (0 :: s.filterMap Event.number).Pairwise (· < ·)) :
    ∃ sh : List (Shape d), (∀ u ∈ sh, NonemptyNodes d u) ∧
      rootGaps d (s.filterMap countEvent) = some (gaps (d+1) sh) ∧
      s.filter keepControl = .architect sh.length :: sh.flatMap (code d) := by
  obtain ⟨sh,g,hc,he⟩ := decodeActualRoot d hr hs
  exact ⟨sh,g,by simp [rootGaps,hc],he⟩

end W19ShapeCodec
