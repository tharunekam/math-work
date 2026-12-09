from pathlib import Path
D=Path(__file__).parent
root=D.parents[1]/'root-live/lean-current'
spokes=[4099,4108,4144,4288,4864,7168]
lines=spokes+[2**i+2**j for i in range(13) for j in range(i) if not any((2**i+2**j)&s==2**i+2**j for s in spokes)]
color=lambda m:sum(i for i in range(12) if (m>>i)&1)%13
assert len(lines)==66 and all(x==y or x&y==0 or color(x)!=color(y) for x in lines for y in lines)
source=(root/'E19ColorTransport.lean').read_text()
source=source[:source.index('#print')]
source+='''namespace E19FullSupport
open E19Certificate

def pencilSpokes : Family :=
  (([4099,4108,4144,4288,4864,7168] : List ℕ).map decode).toFinset

def pencilRows : Finset (ℕ × Fin 13) :=
  (['''+', '.join('('+str(m)+','+str(color(m))+')' for m in lines)+'''] : List (ℕ × Fin 13)).toFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pencilBig : ∀ b ∈ pencilSpokes, ∃ t ∈ pencilRows, decode t.1=b := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pencilPairs : ∀ i j : Point, i<j →
    (∀ a ∈ pencilSpokes, ¬({i,j} : Block) ⊆ a) → ∃ t∈pencilRows,decode t.1={i,j} := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pencilSound : ∀ t∈pencilRows,∀ u∈pencilRows,t.2=u.2 → t.1≠u.1 →
    Disjoint (decode t.1) (decode u.1) := by
  decide +kernel

theorem pencil_coloring (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun b => b.map e) = pencilSpokes)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L, ∀ b∈L, a≠b → (a∩b).card≤1) :
    ∃ c : L → Fin 13, ∀ A B : L, A≠B → (A.val∩B.val).Nonempty → c A≠c B :=
  color_of_table e form minimum linear pencilRows
    (cover_completion pencilRows pencilBig pencilPairs) pencilSound

end E19FullSupport
#print axioms E19FullSupport.pencil_coloring
'''
(D/'SixColoring.lean').write_text(source)
