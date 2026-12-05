"""Build official-sized self-contained Lean files on genuine C12 certificate subtrees."""
from pathlib import Path
import collections,re,json,sys,subprocess,hashlib,base64,tarfile,io,lzma,os
from functools import lru_cache
import geo_tree as geo
here=geo.here; ws=geo.ws
destroot=Path(os.environ.get("VEGA_DEST",str(here)))
for kind in ("proofs","reductions"): (destroot/kind).mkdir(parents=True,exist_ok=True)
bdir=ws/'vega113-analytic/bridge'
c=geo.cell
mod='C00Subtree2' if geo.negative_source else f'C{c:02}'
hdir=geo.folder
full=(Path(geo.negative_source) if geo.negative_source else hdir/f'H1Cell{c:02}.lean').read_text();bridge=(bdir/'H1Bridge.lean').read_text()
scope='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
def strip(s):
 return '\n'.join(l for l in s.splitlines() if not l.startswith(('#print','import ')) and l not in ('set_option maxRecDepth 100000','set_option maxHeartbeats 0'))+'\n'
def scoped(s):
 return re.sub(r'^(?=(?:def|theorem|abbrev|local instance) )',scope,s,flags=re.M)
mathimports='\n'.join(l for l in bridge.splitlines() if l.startswith('import Mathlib'))+'\n'
simple=next((ws/'submission/proofs').glob('*.H4.lean')).read_text()
pair=simple[simple.index('theorem pair0 (w :'):simple.index('theorem child4 (solve :')]
for i,(a,b) in enumerate([(2,3),(3,4)],3):
 pair+=f'''theorem pair{i} (w : Vertex → ℝ) : pairMass w {i} = w (p {a}) + w (p {b}) := by
  change (∑ z ∈ ({{p {a}, p {b}}} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p {a} ∉ ({{p {b}}} : Finset Vertex)), Finset.sum_singleton]
'''
ctx={int(v):s for s,v in re.findall(r'^(def t(\d+) :=[^\n]+)$',full,re.M)}
rows={int(v):s for s,v in re.findall(r'^(def l(\d+) : Linear 13 :=[^\n]+)$',full,re.M)}
leaf={int(v):s for s,v in re.findall(r'^(namespace W113Vega13\.'+mod+r'\.N(\d+)\n[\s\S]*?^end W113Vega13\.'+mod+r'\.N\2)$',full,re.M)}
sol={int(v):s for s,v in re.findall(r'^(theorem solve(\d+) : [^\n]+)$',full,re.M)}
def descendants(i):
 yield i
 if geo.nodes[i]['kind']=='split':
  for c in geo.grouped(i):yield from descendants(c)
def ancestry(path):
 curr=geo.start;walk=[]
 for mask,positive in path:
  assert geo.maskof(curr)==mask
  nxt=geo.nodes[curr]['nonnegative' if positive else 'negative'];walk.append((curr,nxt,mask,positive));curr=nxt
 return walk
def render(i,path,tid):
 walk=ancestry(path);assert walk[-1][1]==i
 nodes=list(descendants(i));inside=set(nodes);anc=([0] if geo.mass_prefix else [])+[a for a,*_ in walk]
 out='import OMAReductions.R_'+tid.rsplit('.H',1)[0].replace('.','_')+'\n'+mathimports+'\n'+strip(bridge)+'\n'
 out+=f'namespace W113Vega13.{mod}\nopen QuadraticCertificate FlatCases\n'
 if geo.negative_source:
  out+=re.search(r'^def domain0 := [\s\S]*?^def domain2 := [^\n]+$',full,re.M)[0]+'\n'
 for v in anc+nodes:
  out+=ctx[v]+'\n'
  if v in rows:out+=rows[v]+'\n'
 out+=f'end W113Vega13.{mod}\n\n'
 for v in nodes:
  if v in leaf:out+=scoped(leaf[v])+'\n\n'
 out+=f'namespace W113Vega13.{mod}\nopen QuadraticCertificate FlatCases\n'
 for v in reversed(nodes):out+=sol[v]+'\n'
 out+=f'end W113Vega13.{mod}\n\nnamespace W113Vega13.PhysicalCase\nopen scoped BigOperators\nopen AffineClosure QuadraticCertificate CanonicalCaseTable {mod} FlatVega\n'+pair
 if geo.negative_source:
  helper=(here/'original00/H1Cell00SevenVertices.lean').read_text()
  name='namespace W113Vega13.OriginalSevenVertexHalf'
  h=helper[helper.index(name):helper.index('theorem sparse_of_seven_le')]
  out=out.replace('namespace W113Vega13.PhysicalCase',h+'end W113Vega13.OriginalSevenVertexHalf\n\nnamespace W113Vega13.PhysicalCase',1)
  out=out.replace(mathimports,mathimports+'import Mathlib.Algebra.BigOperators.Fin\n',1)
 out+='''
private def number (z : Vertex) : ℕ := match z with | .inl i => i.val | .inr j => 5 + j.val
private theorem number_agrees : ∀ z : Vertex, number z = (flatten z).val := by decide +kernel
private noncomputable def signedMass (w : Vertex → ℝ) (m : ℕ) : ℝ :=
  ∑ z, if m.testBit (number z) then w z else -w z
private theorem eval_mask (w : Vertex → ℝ) (m : ℕ) (l : Linear 13)
    (hl : ∀ i, l i = if m.testBit i.val then 1 else -1) :
    evalLinear l (weights w) = signedMass w m := by
  let f : Vertex → ℝ := fun z => if m.testBit (number z) then w z else -w z
  calc
    evalLinear l (weights w) = ∑ i, f (flatten.symm i) := by
      apply Finset.sum_congr rfl
      intro i _
      change (l i : ℝ) * w (flatten.symm i) = _
      rw [hl i]
      by_cases h : m.testBit i.val = true <;> simp [f, number_agrees, h]
    _ = signedMass w m := flatten.symm.sum_comp f
'''
 cutname=tid.rsplit('.H',1)[0];hn=tid.rsplit('.H',1)[1];dest=geo.ns(cutname)+'.H'+hn
 out+='\ntheorem solution : '+dest+' := by\n  intro w cut '+('hpos ' if any(b for _,b in path) else '')+('hneg ' if any(not b for _,b in path) else '')+('hseven ' if geo.negative_source else '')+'h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI\n'
 out+='''  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 12 := by
    funext j
    fin_cases j
'''
 for j,hi in enumerate([False,geo.group>=3,geo.group%2==0,False,False]):
  q='true' if hi else 'false';guard=('h' if j in (1,2) else 'low')+str(j)
  out+=f'    · change decide (11 / 50 ≤ pairMass w {j}) = {q}\n      rw [pair{j}]\n      exact '+(f'decide_eq_true {guard}\n' if hi else f'decide_eq_false (not_le.mpr {guard})\n')
 out+='''  have hs : SparseHalf w := by
    apply chosen_case w hw
    intro hc
    rw [fixed] at hc
    apply sparse_half_of_flat
    let x := weights w
    have v0 : Valid t0 x := CanonicalCaseTable.valid 12 true w hw hc
'''
 if geo.mass_prefix:
  out+=f'''    have v{geo.start} : Valid t{geo.start} x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      have ones : ∀ j : Fin 13, l0 j = 1 := by decide +kernel
      calc
        (0 : ℝ) ≤ 1 := by norm_num
        _ = evalLinear l0 x := by
          simpa only [evalLinear, ones, Int.cast_one, one_mul] using (weights_mass w hw).symm
'''
 for pa,ch,mask,positive in walk:
  out+=f'    have e{pa} : evalLinear l{pa} x = signedMass w {mask} := eval_mask w {mask} l{pa} (by decide +kernel)\n'
  row=f'⟨l{pa}, false⟩' if positive else f'⟨negLinear l{pa}, true⟩'
  out+=f'    have v{ch} : Valid t{ch} x := by\n      refine push_valid 38 t{pa} {row} x v{pa} ?_\n'
  if positive:out+=f'      change 0 ≤ evalLinear l{pa} x\n      rw [e{pa}]\n      exact hpos {mask} (by decide)\n'
  else:out+=f'      change 0 < evalLinear (negLinear l{pa}) x\n      rw [evalLinear_neg, e{pa}]\n      exact neg_pos.mpr (hneg {mask} (by decide))\n'
 out+=f'    exact solve{i} x (fun j => hw.nonneg _) (weights_mass w hw) v{i}\n'
 out+='''  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase
'''
 out+='\ntheorem OMA.solution : '+dest+' := W113Vega13.PhysicalCase.solution\n'
 if geo.negative_source:
  out=out.replace('CanonicalCaseTable.valid 12 true w hw hc','OriginalSevenVertexHalf.valid_seven_region w hw hc (le_of_lt hseven)')
 return out.replace('OuterForms.bits 12','OuterForms.bits '+str(c)).replace('CanonicalCaseTable.valid 12 true','CanonicalCaseTable.valid '+str(c)+' true')
report=[]
def write(kind,tid,i,path,text):
 p=destroot/kind/(tid+'.lean');p.write_text(text)
 report.append({'file':str(p.relative_to(destroot)),'node':i,'signed_path':path,'source_bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
@lru_cache(maxsize=None)
def raw_chars(i):
 if i in leaf:return len(leaf[i])
 return sum(raw_chars(c) for c in geo.grouped(i))
def terminal(i,path,tid):
 if not path or raw_chars(i)>410000:return None
 source=render(i,path,tid)
 return source if len(source.encode())<=524288 else None
def build(i,path,tid):
 source=terminal(i,path,tid)
 if source is not None:
  write('proofs',tid,i,path,source);return
 assert i not in leaf,('individual certificate exceeds the allowed size',i)
 mask=geo.maskof(i);children=geo.grouped(i);expand=set()
 for child,positive in zip(children,[True,False]):
  if geo.nodes[child]['kind']=='split' and terminal(child,path+[(mask,positive)],tid+'.R1.H1') is None:
   expand.add(child)
 rid,s,child=geo.generate(i,path,tid,int(tid.rsplit('.H',1)[1]),expand);write('reductions',rid,i,path,s)
 for k,(j,p) in enumerate(child,1):build(j,p,rid+'.H'+str(k))
if __name__=='__main__':
 build(geo.start,[],geo.rid0+'.H'+str(geo.target_number))
 (destroot/f'{mod}-physical-files.json').write_text(json.dumps(report,indent=2)+'\n')
 print(mod,len(report),sum(a['source_bytes'] for a in report),flush=True)
