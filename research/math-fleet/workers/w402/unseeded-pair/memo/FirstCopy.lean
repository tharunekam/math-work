import MemoGraph

/-! The first actual back-reference in the global 169,648-state certificate,
at preorder 22, maps the graph closed at 12 into the current marked graph. -/
namespace W402.MemoGraph.FirstCopy
open W402.GrowthProgram

def earlier : Board := ⟨21,290735500808924176926869057635449485195657173926750248649497550000644700129267685700224875476782400292374328154181620511820526535326040076⟩
def current : Board := ⟨21,282013436117376894240277171940793430783413477598502400843417392000578741025294785773591374090450731187240321762783489512271154233739313164⟩
def image (i : Nat) : Nat :=
  if i = 4 then 5 else if i = 5 then 4 else if i = 10 then 12 else if i = 11 then 13
  else if i = 12 then 10 else if i = 13 then 11 else i

theorem verified : validCopy earlier current image = true := by decide +kernel

theorem transfer {V : Type u} {edge : V → V → Prop} {a b : V}
    (closed : ¬ Nonempty (Placement edge a b earlier)) :
    ¬ Nonempty (Placement edge a b current) := impossible_of_copy image verified closed

end W402.MemoGraph.FirstCopy
#print axioms W402.MemoGraph.FirstCopy.verified
#print axioms W402.MemoGraph.FirstCopy.transfer
