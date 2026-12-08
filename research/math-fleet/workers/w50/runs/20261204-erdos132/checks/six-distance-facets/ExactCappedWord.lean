import ElevenCappedDeck

namespace Erdos132.ExactCappedWord
open Erdos132.ElevenTemplateBudget

def closingStar : List Nat := [2,1,0,0,4,2,3,1,3,4]

def missing (r : Counts) : Nat :=
  (colors.find? fun k => decide (insertColour r k=twos)).getD 5

set_option maxRecDepth 100000 in
private theorem recognized : words.all (fun w => decide (fromWord w≠model139 ∨ w=word139))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem uniqueMissing : model139.rows.all (fun r => colors.all
    (fun k => decide (insertColour r k≠twos ∨ missing r=k)))=true := by decide +kernel

/-- Under the capped ten-site deletion test there is a single possible
labelled founding word and a single possible vector of incident colours. -/
theorem one_extension (w incoming : List Nat) (listed : w∈words) (ten : incoming.length=10)
    (valid : ∀ k∈incoming, k∈colors)
    (cards : ∀ p∈withStar w incoming, ∃ c∈models,
      extremes (deleted (histogram (w++incoming)) p.1 p.2)=extremes c.base)
    (cap : (extremes (histogram (w++incoming))).2≤13) : w=word139 ∧ incoming=closingStar := by
  obtain ⟨model,_,balanced⟩ := capped_word w incoming listed ten valid cards cap
  have uniqueBase : w=word139 := by
    have chk := List.all_eq_true.mp recognized w listed
    simpa [model] using chk
  let xs := withStar w incoming
  have nr : (fromWord w).rows.length=10 := by simp [fromWord]
  have fst : xs.map Prod.fst=(fromWord w).rows :=
    List.map_fst_zip (l₁:=(fromWord w).rows) (l₂:=incoming) (by omega)
  have snd : xs.map Prod.snd=incoming :=
    List.map_snd_zip (l₁:=(fromWord w).rows) (l₂:=incoming) (by omega)
  have agree (p : Counts × Nat) (hp : p∈xs) : missing p.1=p.2 := by
    have row : p.1∈model139.rows := by
      rw [← model,← fst]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    have colour := valid p.2 (snd ▸ List.mem_map.mpr ⟨p,hp,rfl⟩)
    have chk := List.all_eq_true.mp (List.all_eq_true.mp uniqueMissing p.1 row) p.2 colour
    simpa [balanced p hp] using chk
  have marked : xs.map (fun p => missing p.1)=xs.map Prod.snd :=
    List.map_congr_left.mpr agree
  have recover : (fromWord w).rows.map missing=incoming := calc
    (fromWord w).rows.map missing=(xs.map Prod.fst).map missing := congrArg (List.map missing) fst.symm
    _=xs.map (fun p => missing p.1) := by rw [List.map_map]; rfl
    _=xs.map Prod.snd := marked
    _=incoming := snd
  rw [model] at recover
  have exactStar : model139.rows.map missing=closingStar := by decide
  exact ⟨uniqueBase,recover.symm.trans exactStar⟩

/-- Distance labels read before and after adjoining vertex 10 to the ten-site template. -/
def starColour (w incoming : List Nat) (i j : Fin 11) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  if b=10 then incoming[a]?.getD 0 else w[a*(19-a)/2+b-a-1]?.getD 0

end Erdos132.ExactCappedWord
#print axioms Erdos132.ExactCappedWord.one_extension
