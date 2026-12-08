import NineCoreSpectra
import Mathlib.Data.Finset.Sort

namespace Erdos132.ElevenNineCircumradius
open Finset Erdos132.NineRhombus (Site key)
open Erdos132.NineCoreSpectra (root5524)
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

def coeff : ℕ → ℤ
  | 0 => 3
  | 1 => 7
  | 2 => 4
  | 3 => 1
  | _ => 0

def side (i j : Site) : ℤ := coeff (key root5524 i j)

def test (i j k : Site) : Bool :=
  let a := side i j
  let b := side j k
  let c := side i k
  decide (7*(2*a*b+2*a*c+2*b*c-a^2-b^2-c^2)=a*b*c)

/-- Four monotonically indexed anchors cannot all have their three-point
circumradii equal to the second short radius of the canonical word. -/
theorem forbidden_four : ∀ i j k l : Site, i<j → j<k → k<l →
    ¬(test i j k=true ∧ test i j l=true ∧ test i k l=true ∧ test j k l=true) := by
  decide +kernel

/-- Choose the first four ordered members of a purported oversized row. -/
theorem card_le_three (s : Finset Site)
    (good : ∀i∈s,∀j∈s,∀k∈s,i<j → j<k → test i j k=true) : s.card≤3 := by
  by_contra! big
  let asc := s.orderEmbOfFin rfl
  let v (i : Fin 4) : Fin s.card := ⟨i.val,by have := i.isLt; omega⟩
  have inc (i j : Fin 4) (h : i<j) : asc (v i)<asc (v j) :=
    asc.strictMono (show v i<v j from h)
  have member (i : Fin 4) : asc (v i)∈s := s.orderEmbOfFin_mem rfl (v i)
  apply forbidden_four _ _ _ _ (inc 0 1 (by decide)) (inc 1 2 (by decide)) (inc 2 3 (by decide))
  exact ⟨good _ (member 0) _ (member 1) _ (member 2) (inc 0 1 (by decide)) (inc 1 2 (by decide)),
    good _ (member 0) _ (member 1) _ (member 3) (inc 0 1 (by decide)) (inc 1 3 (by decide)),
    good _ (member 0) _ (member 2) _ (member 3) (inc 0 2 (by decide)) (inc 2 3 (by decide)),
    good _ (member 1) _ (member 2) _ (member 3) (inc 1 2 (by decide)) (inc 2 3 (by decide))⟩

end Erdos132.ElevenNineCircumradius
#print axioms Erdos132.ElevenNineCircumradius.forbidden_four
#print axioms Erdos132.ElevenNineCircumradius.card_le_three
