/-
SPDX-License-Identifier: Apache-2.0

Canonical incoming heights in an ordered leaf tree and the marked
maximum scan. Unmarked physical leaves are retained in the scan.
-/
import W19MarkedForest

namespace W19PrunedGeometry
open W19MarkedForest W19FreedomProgram W19ShortlexFreedom

/-- Return the successive interval maxima up to and including a marked
leaf, resetting after each mark. The second component is the final tail. -/
def scan (carry : ℕ) : List (ℕ × Bool) → List ℕ × ℕ
  | [] => ([],carry)
  | (g,false)::zs => scan (max carry g) zs
  | (g,true)::zs => let z := scan 0 zs; (max carry g :: z.1,z.2)

theorem scan_append (q : ℕ) (u v : List (ℕ × Bool)) :
    scan q (u++v) = ((scan q u).1 ++ (scan (scan q u).2 v).1, (scan (scan q u).2 v).2) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rcases a with ⟨a,b⟩
    cases b with
    | false => exact ih (max q a)
    | true => simp only [List.cons_append,scan,ih,List.cons_append]

/-- Only the first nonempty physical child inherits `entry`; every later
nonempty child is entered through the current node's height H. -/
def forestGaps {A : Type} (raw : A → List ℕ) (g : ℕ → A → List ℕ) (H e : ℕ) : List A → List ℕ
  | [] => []
  | x::xs => g e x ++ forestGaps raw g H (if (raw x).isEmpty then e else H) xs

/-- All children present in a pruned forest carry a mark, so there are
no empty physical children that can consume the first-entry value. -/
def shapeForest {S : Type} (g : ℕ → S → List ℕ) (H e : ℕ) : List S → List ℕ
  | [] => []
  | x::xs => g e x ++ shapeForest g H H xs

def shapeGaps : (h : ℕ) → ℕ → Shape h → List ℕ
  | 0, e, _ => [e]
  | h+1, e, cs => shapeForest (shapeGaps h) (h+1) e cs

/-- Attach mark flags to actual physical heights. The lengths match for
all actual painted traces; no missing-leaf truncation is used in proofs. -/
def tagged (gs : List ℕ) (ts : List Token) := gs.zip (ts.map Prod.snd)

theorem tagged_append {a b : List ℕ} {u v : List Token} (h : a.length = u.length) :
    tagged (a++b) (u++v) = tagged a u ++ tagged b v := by
  rw [tagged,List.map_append,List.zip_append (by simpa using h : a.length = (u.map Prod.snd).length)]
  rfl

/-- Numeric code for the graph: actual height g in 1..4 maps to g−1. -/
def code (g : ℕ) : Fin 4 := ⟨min (g-1) 3,by omega⟩

theorem decode_code {g : ℕ} (h1 : 1 ≤ g) (h4 : g ≤ 4) : (code g).val + 1 = g := by
  simp only [code]; omega

end W19PrunedGeometry
