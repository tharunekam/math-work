from pathlib import Path
d=Path(__file__).resolve().parent; s=(d/'sibling.lean').read_text();sections=s[s.index('theorem crossWalk'):s.index('theorem main')];a=s.index('  have card :',s.index('theorem main'));b=s.index('    rcases triangle W',a);orig=s[a:b];orig=orig.replace('exact triangleLift edge','exact Or.inl (triangleLift edge').replace('(Or.inr rfl)\n    by_cases link','(Or.inr rfl))\n    by_cases link').replace('(Or.inl rfl)\n    let W','(Or.inl rfl))\n    let W')
p='''import Completion

/-! The two deleted networks, the cut argument, and the path-closing construction are adapted
from @wispiANt's canonical Erdős 64 reduction R1.H1.R1.H2.R1. The universal lift records
both exact lengths for the rooted triangle and the +2 length for a suppressed root. -/
namespace W405
open SimpleGraph
open scoped Classical

'''+sections+'''private theorem triangleLengths {V : Type} {G : SimpleGraph V} {a b r x y : V}
    (ab : G.Adj a b) (ar : G.Adj a r) (br : G.Adj b r) (ax : G.Adj a x) (by' : G.Adj b y)
    (xb : x ≠ b) (xr : x ≠ r) (p : G.Walk x y) (hp : p.IsPath)
    (aFresh : a ∉ p.support) (bFresh : b ∉ p.support) (rFresh : r ∉ p.support)
    (j : ℕ) (hj : j = 3 ∨ j = 4) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = p.length + j := by
  let q := p.concat by'.symm
  have qp : q.IsPath := hp.concat bFresh by'.symm
  have qa : a ∉ q.support := by simp [q,Walk.support_concat,aFresh,ab.ne]
  rcases hj with rfl | rfl
  · obtain ⟨c,hc,hl⟩ := closePath ax ab q qp qa xb
    have len : q.length = p.length + 1 := p.length_concat _
    exact ⟨a,c,hc,by omega⟩
  · have qr : r ∉ q.support := by simp [q,Walk.support_concat,rFresh,br.ne.symm]
    obtain ⟨c,hc,hl⟩ := closePath ax ar (q.concat br) (qp.concat qr br)
      (by simp [Walk.support_concat,qa,ar.ne]) xr
    have len : (q.concat br).length = p.length + 2 := by simp [q,Nat.add_assoc]
    exact ⟨a,c,hc,by omega⟩

theorem extraction : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R3.H1 := by
  intro V G _ _ conn r rd cub safe
  classical
  by_cases dy : Dyadic G
  · exact Or.inl dy
  have smaller (W : Set V) (hr : r ∉ W) : Fintype.card W < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : W → V) Subtype.val_injective
    rintro surj
    obtain ⟨u,eq⟩ := surj r
    exact hr (eq ▸ u.property)
'''+orig+'''    have noCycle : ¬ Dyadic (G.induce W) := by
      rintro ⟨k,u,c,hk,hc,hl⟩
      exact dy (survives c hk hc hl)
    apply Or.inr
    apply complete G r (G.induce W) X Y (smaller W (fun h => h.1 rfl)) xy link dx dy interior
      (networkCuts G conn safe W X Y a b ports) noCycle
    apply Or.inr
    intro p hp j hj
    let proj := (Embedding.induce (G := G) W).toHom
    obtain ⟨v,c,hc,hl⟩ := triangleLengths edge ra.symm rb.symm ax by' xb xr (p.map proj)
      (hp.map Subtype.val_injective) (avoids p (fun h => h.2.1 rfl))
      (avoids p (fun h => h.2.2 rfl)) (avoids p (fun h => h.1 rfl)) j hj
    exact ⟨v,c,hc,hl.trans (congrArg (· + j) (p.length_map proj))⟩
'''+s[s.index('  · let W : Set V := {u | u ≠ r}\n',b):s.index('    rcases plain W',b)]+'''    have noCycle : ¬ Dyadic (G.induce W) := by
      rintro ⟨k,u,c,hk,hc,hl⟩
      exact dy (survives c hk hc hl)
    apply Or.inr
    apply complete G r (G.induce W) A B (smaller W (by simp [W])) ne edge dx dy interior
      (networkCuts G conn safe W A B r r ports) noCycle
    apply Or.inl
    intro p hp
    let proj := (Embedding.induce (G := G) W).toHom
    obtain ⟨c,hc,hl⟩ := closePath ra rb (p.map proj) (hp.map Subtype.val_injective)
      (avoids p (by simp [W])) ab
    exact ⟨c,hc,hl.trans (congrArg (· + 2) (p.length_map proj))⟩

end W405
'''
p=p.replace('by_cases dy : Dyadic G','by_cases hasCycle : Dyadic G').replace('exact Or.inl dy\n','exact Or.inl hasCycle\n').replace('exact dy (survives','exact hasCycle (survives')
p=p.replace('theorem extraction :','set_option maxHeartbeats 4000000 in\ntheorem extraction :',1)
p=p.replace('  by_cases hasCycle : Dyadic G','  change Dyadic G ∨ Marked G r\n  by_cases hasCycle : Dyadic G',1)
(d/'Extraction.lean').write_text(p)

