"""Lift small red-set obstructions by affine maps. Check each clause with explicit AP reasons."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import gcd
import json,hashlib
p=Path(__file__).resolve().parent
src=p.parent/'certificate'/'h4.cnf'
rows=src.read_text().splitlines()
base=[tuple(map(int,s.split()[:-1])) for s in rows[1:]]
idx={frozenset(c):i for i,c in enumerate(base,1)}
patterns=[]
for line in (p/'negative-motifs.txt').read_text().splitlines():
    rr,ap=line.split('|')
    R=tuple(map(int,rr.split()))
    if len(R)>7 or gcd(*R)!=1:continue
    a,d=map(int,ap.split())
    patterns.append((R,a,d))
def triples(R,a,d):
    result=[]
    for z in range(a,a+17*d,d):
        pair=next(( (x,y) for x,y in combinations(R,2) if z in (2*x-y,2*y-x) or 2*z==x+y),None)
        assert pair and z not in R,(R,z)
        result.append((*pair,z))
    return result
families={}
for R,a,d in patterns:
    # normalize mirror images to one congruence class
    data=min((R,a,d),(tuple(R[-1]-x for x in R[::-1]),R[-1]-a-16*d,d))
    families[data]=triples(*data)
extra={}
for (R,a,d),steps in families.items():
    for sgn in (-1,1):
        Lo=min(0,sgn*R[-1],sgn*a,sgn*(a+16*d)); Hi=max(0,sgn*R[-1],sgn*a,sgn*(a+16*d))
        for h in range(1,277//(Hi-Lo)+1):
            for shift in range(1-h*Lo,279-h*Hi):
                f=lambda z:shift+h*sgn*z
                c=tuple(sorted(-f(z) for z in R))
                if c in extra:continue
                # Reversed order does not matter to the CNF clauses.
                hints=[idx[frozenset(-f(z) for z in e)] for e in steps]
                hints.append(idx[frozenset(f(a+i*d) for i in range(17))])
                vals=set(c)
                for i,clauseid in enumerate(hints):
                    left=[x for x in base[clauseid-1] if x not in vals]
                    assert (not left) if i==17 else (len(left)==1 and -left[0] not in vals)
                    if i<17:vals.add(-left[0])
                extra[c]=hints
# All accepted six-literal subclauses from the lifting can be used for subsumption.
smaller={c for c in extra if len(c)==6}
out=[c for c in extra if len(c)==6 or not any(z in smaller for z in combinations(c,6))]
out.sort(key=lambda c:(len(c),c))
for width in [6,7]:
    selected=[c for c in out if len(c)<=width]
    b=('p cnf 278 '+str(len(base)+len(selected))+'\n'+'\n'.join(rows[1:])+'\n'+''.join(' '.join(map(str,c))+' 0\n' for c in selected)).encode()
    (p/f'motif{width}.cnf').write_bytes(b)
(p/'motif-templates.json').write_text(json.dumps([{'R':r,'start':a,'step':d,'reasons':h} for (r,a,d),h in families.items()],separators=(',',':'))+'\n')
print(json.dumps({'template_count':len(families),'raw_by_size':dict(Counter(map(len,extra))),'subsumption_trimmed_by_size':dict(Counter(map(len,out))),'template_bytes':(p/'motif-templates.json').stat().st_size,'6_example':{'red':[0,3,5,12,14,17],'blue_start':-17,'blue_step':3,'reasons':triples((0,3,5,12,14,17),-17,3)},'all_original_propagation_hints_checked':True},indent=2))
