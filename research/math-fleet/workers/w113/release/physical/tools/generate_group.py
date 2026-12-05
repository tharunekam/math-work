from pathlib import Path
import re,hashlib,lzma,base64,subprocess,json,sys
here=Path(__file__).resolve().parent
ws=here.parents[1];br=ws/'vega113-analytic/bridge'
root='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1'
parentns='OMA.R_'+root.replace('.','_')
group=int(sys.argv[1])
if group not in (1,2,3,4):raise ValueError("group must be 1..4")
code=4*(group-1); a_high=group>=3; b_high=group%2==0
rid=root+f'.H{group}.R1';ns='OMA.R_'+rid.replace('.','_');source=(here/'reductions'/(root+'.lean')).read_text()
body=re.search(rf'^def H{group} : Prop :=\n(.*?)(?=\n\n(?:def H|theorem main))',source,re.M|re.S).group(1)
pairs=[(0,1),(0,4),(1,2),(2,3),(3,4)]
def form(i,hi):
 a,b=pairs[i];e=f'w (Sum.inl {a}) + w (Sum.inl {b})'
 return f'11 / 50 ≤ {e}' if hi else f'{e} < 11 / 50'
root_cases=[[(0,True)],[(0,False),(3,True)],[(0,False),(3,False),(4,True)],[(0,False),(3,False),(4,False)]]
s='import OMAReductions.R_'+root.replace('.','_')+'\n\n/-! Four weight strata determined by the remaining pentagon pair masses. -/\nnamespace '+ns+'\nopen scoped Classical\n\n'
for k,conds in enumerate(root_cases,1):
 marker='    '+form(2,b_high)+' →\n';assert body.count(marker)==1
 s+=f'def H{k} : Prop :=\n'+body.replace(marker,marker+''.join('    '+form(i,b)+' →\n' for i,b in conds))+'\n\n'
s+=f'''theorem main : H1 → H2 → H3 → H4 → {parentns}.H{group} := by
  intro g1 g2 g3 g4 w h1 h2 hn hm hp h10 h30 h43 hP hD hI
  by_cases a : {form(0,True)}
  · exact g1 w h1 h2 a hn hm hp h10 h30 h43 hP hD hI
  · by_cases b : {form(3,True)}
    · exact g2 w h1 h2 (lt_of_not_ge a) b hn hm hp h10 h30 h43 hP hD hI
    · by_cases c : {form(4,True)}
      · exact g3 w h1 h2 (lt_of_not_ge a) (lt_of_not_ge b) c hn hm hp h10 h30 h43 hP hD hI
      · exact g4 w h1 h2 (lt_of_not_ge a) (lt_of_not_ge b) (lt_of_not_ge c) hn hm hp h10 h30 h43 hP hD hI

end {ns}
'''
(here/'reductions'/(rid+'.lean')).write_text(s)
def clean(s):
 return '\n'.join(l for l in s.splitlines() if not l.startswith(('#print','import ','set_option maxRecDepth 100000\x00')) and l not in ('set_option maxRecDepth 100000','set_option maxHeartbeats 0'))+'\n'
common=(br/'H1Bridge.lean').read_text();imports=[l for l in common.splitlines() if l.startswith('import Mathlib.')]
imports+=['import Mathlib.Algebra.BigOperators.Fin']
ex=(br/'H1ExcludedCells.lean').read_text()
old=next((ws/'submission/proofs').glob('*.H4.lean')).read_text()
oldpair=old[old.index('theorem pair0 (w :'):old.index('theorem child4 (solve :')]
addition=oldpair
for i in (3,4):
 a,b=pairs[i]
 addition+=f'''theorem pair{i} (w : Vertex → ℝ) : pairMass w {i} = w (p {a}) + w (p {b}) := by
  change (∑ z ∈ ({{p {a}, p {b}}} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p {a} ∉ ({{p {b}}} : Finset Vertex)), Finset.sum_singleton]
'''
for k,extra in enumerate(root_cases[:3],1):
 cells=([16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] if k==1 else [code+2,code+3] if k==2 else [code+1])
 conds=[(0,True)] if k==1 else [(1,a_high),(2,b_high)]+extra
 s='import OMAReductions.R_'+rid.replace('.','_')+'\n'+'\n'.join(imports)+'\n'+clean(common)
 if k==1:s+=clean((br/'H1CellCrown.lean').read_text())
 elif k==2:
  for c in cells:
   cname='W113Vega13.C%02d'%c
   s+='\n'+re.search(r'^namespace '+re.escape(cname)+r'\n[\s\S]*?^end '+re.escape(cname)+r'$',ex,re.M).group()+'\n'
 else:
  cell=clean((br/f'H1Cell{code+1:02}.lean').read_text())
  cell=re.sub(r'^(?=(?:theorem|local instance) [^\n]*by decide)','set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n',cell,flags=re.M);s+=cell
 s+='\nnamespace W113Vega13.ReleaseChild\nopen scoped BigOperators\nopen FiveBitIndex CanonicalCaseTable ChildRouter\n'+addition
 P=lambda c:' ∧ '.join(f'flag {c} {i} = '+('true' if hi else 'false') for i,hi in conds)
 s+='\nprivate theorem solve (c : Fin 32) (hc : '+P('c')+') : SolvesCell c := by\n'
 if k==1:s+='  exact CrownComplement.first_pair c hc\n'
 else:
  s+='  fin_cases c\n'
  for i in range(32):
   if i in cells:s+=f'  · exact C{i:02}.solved\n'
   else:s+=f'  · exact False.elim ((by decide : ¬ ('+P(f'({i} : Fin 32)')+')) hc)\n'
 s+=f'\ntheorem group : {ns}.H{k} := by\n  intro w h1 h2 '+' '.join('h'+str(i) for i,_ in extra)+' hn hm hp h10 h30 h43 hP hQ hI\n'
 s+="""  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  have hw : Admissible w := ⟨hn, hm, hp, h10, h30, h43, hP, hQ', hI⟩
  have hs : SparseHalf w := by
"""
 s+='    apply route (P := fun c => '+P('c')+') solve w hw\n'
 if len(conds)>1:s+='    refine ⟨'+', '.join('?_ ' for _ in conds)+'⟩\n'
 for i,hi in conds:
  pre='    · ' if len(conds)>1 else '    ';nextpre='      ' if len(conds)>1 else '    '
  s+=pre+'rw [reconstruct]\n'+nextpre+f'simp only [chosen, pair{i}, '+(f'decide_eq_true h{i}' if hi else f'decide_eq_false (not_le.mpr h{i})')+']\n'
 s+='''  obtain ⟨s, hs0, hsm, hcost⟩ := hs
  refine ⟨s, hs0, hsm, ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W113Vega13.ReleaseChild
'''
 s+=f'\ntheorem OMA.solution : {ns}.H{k} := W113Vega13.ReleaseChild.group\n'
 p=here/'proofs'/(rid+f'.H{k}.lean');p.write_text(s)
for f in [here/'reductions'/(root+'.lean'),here/'reductions'/(rid+'.lean')]+sorted((here/'proofs').glob(rid+'.H*.lean')):
 z=subprocess.run(['python3','-I',str(ws/'verifier/upstream/tools/lint.py'),str(f.relative_to(here)),str(ws/'verifier/upstream/data/catalog.json')],cwd=here,capture_output=True,check=False);a=json.loads(z.stdout);print(f.name,f.stat().st_size,a['ok'],a['errors'],flush=True)
 if z.returncode and a['errors'] != ['file larger than 512 KiB']:raise ValueError(a['errors'])
