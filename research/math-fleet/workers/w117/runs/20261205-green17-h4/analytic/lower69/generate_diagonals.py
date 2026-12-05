"""Emit ordinary direct proofs after back-slicing the individual original progression consequences."""
from pathlib import Path
from itertools import product
import hashlib,json,sys
dst=Path(sys.argv[1]);dst.mkdir(parents=True,exist_ok=True);records=Path(sys.argv[2]);evidence=json.loads((records/'diagonal-four69.json').read_text());single=json.loads((records/'single-four69.json').read_text())
N=278;records_by_id=[(False,a,d,[-(a+1),-(a+d+1),-(a+2*d+1)]) for d in range(1,139) for a in range(N-2*d)]+[(True,a,d,[a+t*d+1 for t in range(17)]) for d in range(1,18) for a in range(N-16*d)]
def base_rows(p):
 return {((s+2*i+1)*(1 if i in [b,b+17,b+22,b+39] else -1)):(side,i) for side,(s,b) in enumerate(p) for i in range(69)}
def gen(p,hints):
 fixed=base_rows(p);needed=set();kept=[]
 for id,l in reversed(hints):
  if l and l not in needed:continue
  needed.discard(l)
  c=records_by_id[id-1][3];assert l in c or not l
  needed.update(-k for k in c if k!=l);kept.append((id,l))
 kept.reverse()
 assert needed<=fixed.keys() and kept[-1][1]==0
 v=lambda l:'v'+str(abs(l))
 m='diagonal_'+'_'.join(str(a)+'_'+str(b) for a,b in p);s=f'theorem {m} (f : Nat → Bool) (m : Green17Tight139.Original278 f)'
 label=lambda side: ('p' if any(fixed[l][0]==side for l in needed) else '_p')+str(side)
 for side,(pos,u) in enumerate(p):s+=f' ({label(side)} : Pattern f {pos} {u})'
 s+=' : False := by\n'
 for l in sorted(needed,key=abs):
  side,i=fixed[l];bit='true' if l>0 else 'false'
  term=f'(p{side} {i} (by decide)).mpr (by decide)' if l>0 else f'blueAt p{side} {i} (by decide) (by decide)'
  s+=f'  have {v(l)} : f {abs(l)-1}={bit} := {term}\n'
 for id,l in kept:
  blue,a,d,cl=records_by_id[id-1];rule=f'no_blue f m {a} {d} (by decide) (by decide)' if blue else f'm.free {a} {d} (by decide) (by decide)'
  term=rule+' '+' '.join('branch' if k==l else v(-k) for k in cl)
  if l:
   bit='true' if l>0 else 'false';lemma='forceTrue' if l>0 else 'forceFalse'
   s+=f'  have {v(l)} : f {abs(l)-1}={bit} := {lemma} _ (fun branch => {term})\n'
  else:s+='  exact '+term+'\n'
 return s+'\n',m,len(kept)
parts={};stats=[]
for a,b in [(0,139),(1,138)]:
 for t in range(13,17):
  bodies=[]
  for u in range(13,17):
   key=f'{a}_{t}_{b}_{u}';txt,m,n=gen([(a,t),(b,u)],evidence[key]['initial']);bodies.append(txt);stats.append([m,n])
  name=f'Diag{a}T{t}';parts[name]=bodies
for a in [0,1,138,139]:
 names=[]
 for t in range(13,17):
  r=single[f'{a}_{t}']
  if r['kind']!='unit':continue
  txt,m,n=gen([(a,t)],r['initial']);names.append(txt);stats.append([m,n])
 parts['Single'+str(a)]=names
root='import Four69Rules\n\nnamespace Green17Four69\nset_option maxHeartbeats 0\n\n'+''.join(''.join(v) for v in parts.values())+'\n'+''.join('#print axioms '+n+'\n' for n,k in stats)+'end Green17Four69\n'
(dst/'Four69Direct.lean').write_text(root)
s='import Four69Direct\nimport Four69Extended\nimport Four69All\n\nnamespace Green17Four69\nopen Green17Prefix204 Green17Tight139\n\n'
s+='''private theorem pattern_of (f : Nat → Bool) (m : Original278 f) (s : Nat) (fit : s+68*2<278)
    (cap : count (grid f s 2) 0 69≤4) : ∃ t : Nat, (t=13 ∨ t=14 ∨ t=15 ∨ t=16) ∧ Pattern f s t := by
  obtain ⟨free,hit⟩ := grid_geometry f m s 2 (by decide) fit
  obtain ⟨t,lo,hi,h⟩ := classify (grid f s 2) free hit cap
  exact ⟨t,by omega,h⟩

'''
for a,b in [(0,139),(1,138)]:
 name=f'at_least_five_{a}_{b}'
 s+=f'''theorem {name} (f : Nat → Bool) (m : Original278 f) :
    5≤count (grid f {a} 2) 0 69 ∨ 5≤count (grid f {b} 2) 0 69 := by
  by_cases left : 5≤count (grid f {a} 2) 0 69
  · exact Or.inl left
  by_cases right : 5≤count (grid f {b} 2) 0 69
  · exact Or.inr right
  obtain ⟨t,ht,l⟩ := pattern_of f m {a} (by decide) (by omega)
  obtain ⟨u,hu,r⟩ := pattern_of f m {b} (by decide) (by omega)
  rcases ht with e|e|e|e <;> subst t <;> rcases hu with e|e|e|e <;> subst u
'''
 for t,u in product(range(13,17),repeat=2):s+=f'  · exact False.elim (diagonal_{a}_{t}_{b}_{u} f m l r)\n'
 s+=f'\n#print axioms {name}\n\n'
s+='end Green17Four69\n'
(dst/'Diagonal69.lean').write_text(s)
(dst/'diagonal-sources.json').write_text(json.dumps({'direct_original_geometries':len(stats),'steps':sum(z[1] for z in stats),'direct_roots':stats,'modules':['Four69Direct'],'sources':{k:hashlib.sha256((dst/(k+'.lean')).read_bytes()).hexdigest() for k in ['Four69Direct','Diagonal69']}},indent=2)+'\n')
print('genuine original clauses after dependency slicing:',len(stats),sum(z[1] for z in stats))
