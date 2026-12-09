from pathlib import Path
D=Path(__file__).parent
root=D.parents[1]
canon=list((D/'canonical/reductions').glob('*.lean'))[0]
name='OMA.R_'+canon.stem.replace('.','_')
budget=(root/'w632/reducer-prefix.lean.txt').read_text().split('namespace E19PairBudget',1)[1].split('/-- An exact accounting')[0]
parts=['import '+name.replace('OMA.R_','OMAReductions.R_')+'\n\n','namespace E19PairBudget'+budget+'end E19PairBudget\n\n']
for f in ['SixConcurrency.lean','SixCliqueAndTips.lean','SixPetalCoordinates.lean','SixColoring.lean']:
    body=(D/f).read_text()
    parts.append('\n'.join(s for s in body.splitlines() if not s.startswith(('import ','#print ')))+'\n\n')
p=(root/'root-live/lean-current/E19PencilFinset.lean').read_text()
p=p[p.index('namespace E19PencilFinset'):p.index('#print')]
p=p.replace('set_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\n','set_option maxRecDepth 10000 in\nset_option maxHeartbeats 0 in\n')
parts.append(p+'\n')
parts.append('''theorem OMA.solution : PARENT.H1 := by
  classical
  intro L minimum linear cover total six sizes hard fullSupport
  let S := L.filter (fun a => 3≤a.card)
  have subsetL : S⊆L := Finset.filter_subset _ _
  have big : ∀ a∈S,3≤a.card := fun a ha => (Finset.mem_filter.mp ha).2
  have restrictLin : ∀ a∈S,∀ b∈S,a≠b → (a∩b).card≤1 :=
    fun a ha b hb => linear a (subsetL ha) b (subsetL hb)
  have incidence := E19PairBudget.six_size_sum S
    (fun a ha => ⟨big a ha,sizes a (subsetL ha)⟩) six
    (E19PairBudget.budget_23 L minimum linear cover total)
  have clique := E19FullSupport.six_clique S six hard
  obtain ⟨v,hub⟩ := E19FullSupport.six_concurrent S six restrictLin clique fullSupport incidence
  have two := E19FullSupport.two_tips S six v restrictLin hub big
  obtain ⟨e,coords⟩ := E19FullSupport.pencil_coordinates S six v hub two
    (E19FullSupport.erased_pairwise S v restrictLin hub)
  apply E19FullSupport.pencil_coloring e.toEmbedding _ minimum linear
  exact coords.trans E19PencilFinset.masks_eq_spokes.symm

'''.replace('PARENT',name).replace('OMA.PROOF','OMA.P_'+canon.stem.replace('.','_')+'_H1'))
s=''.join(parts)
target=D/'canonical/proofs'/(canon.stem+'.H1.lean')
target.parent.mkdir(exist_ok=True)
target.write_text(s)
print(target.name,len(s.encode()))
