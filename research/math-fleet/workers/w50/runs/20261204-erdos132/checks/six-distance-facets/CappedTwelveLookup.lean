import SixColourWords

namespace Erdos132.CappedTwelveLookup
open Erdos132.SixColourFacets (words12 words13)

def hue (n : Nat) (w : String) (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  ((w.toList[a*(2*n-1-a)/2+b-a-1]?).getD '0').toNat-'0'.toNat

def degree (n : Nat) (w : String) (i c : Nat) : Nat :=
  ((List.range n).filter fun j => decide (i≠j ∧ hue n w i j=c)).length

def counts (w : String) : List Nat := ['0','1','2','3','4','5'].map w.toList.count
def capped (w : String) : Bool := (counts w).all (fun x => decide (x≤15))
def word (i : Nat) := words12[i]?.getD ""
def closing : List Nat := [5,3,1,2,2,0,1,3,4,0,5,4]
def closedHue (i j : Nat) : Nat :=
  if max i j=12 then closing[min i j]?.getD 0 else hue 12 (word 12) i j

set_option maxRecDepth 100000 in
theorem capped_words : words12.filter capped=[word 12,word 13,word 14] := by decide

set_option maxRecDepth 100000 in
theorem profiles :
    counts (word 12)=[11,11,11,11,11,11] ∧
    counts (word 13)=[6,12,12,12,12,12] ∧
    counts (word 14)=[11,11,11,11,11,11] := by decide

set_option maxRecDepth 100000 in
theorem short_polygon_degrees : ∀ i : Fin 12, ∀ c : Fin 6, degree 12 (word 13) i c≤2 := by decide

set_option maxRecDepth 100000 in
theorem centered_vertex : degree 12 (word 14) 9 5=11 := by decide

set_option maxRecDepth 100000 in
theorem unique_deficit : ∀ i : Fin 12, ∀ c : Fin 6,
    degree 12 (word 12) i c + (if c.val=closing[i.val]?.getD 6 then 1 else 0)=2 := by decide

/-- In a full graph with degree two at every hue, the new star of the
punctured word is determined at every old site. -/
theorem forced_star (star : Fin 12 → Fin 6)
    (degreeTwo : ∀ i c, degree 12 (word 12) i.val c.val + (if c=star i then 1 else 0)=2) :
    ∀ i, (star i).val=closing[i.val]?.getD 6 := by
  intro i
  have actual := degreeTwo i (star i)
  have required := unique_deficit i (star i)
  simp only [if_pos rfl] at actual
  by_contra different
  rw [if_neg different] at required
  omega

set_option maxRecDepth 100000 in
theorem closed_is_regular : ∀ i j : Fin 13, i≠j →
    closedHue i j=hue 13 (words13[2]?.getD "") i j := by decide

end Erdos132.CappedTwelveLookup
#print axioms Erdos132.CappedTwelveLookup.capped_words
#print axioms Erdos132.CappedTwelveLookup.profiles
#print axioms Erdos132.CappedTwelveLookup.short_polygon_degrees
#print axioms Erdos132.CappedTwelveLookup.centered_vertex
#print axioms Erdos132.CappedTwelveLookup.unique_deficit
#print axioms Erdos132.CappedTwelveLookup.forced_star
#print axioms Erdos132.CappedTwelveLookup.closed_is_regular
