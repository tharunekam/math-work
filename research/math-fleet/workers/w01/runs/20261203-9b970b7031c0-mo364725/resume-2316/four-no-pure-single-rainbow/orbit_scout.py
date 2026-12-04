from collections import Counter
from itertools import permutations,product,combinations
from math import gcd
from pathlib import Path
import json
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
from single_triple import norm,bits
from lift_search import det
root=Path(__file__).parent
def main():
    d=json.loads((root/'stage1.json').read_text());ts=list(map(tuple,d['original_types']));index={v:i for i,v in enumerate(ts)}
    lifts=json.loads((root/'stage2.json').read_text())['survivors']
    transforms=[]
    for p in permutations((1,2,3)):
        for s in product((-1,1),repeat=3):
            transforms.append([index[norm((v[0],*(a*v[j]for a,j in zip(s,p))))[0]]for v in ts])
    reps=sorted({min(sum(1<<t[i]for i in bits(m))for t in transforms)for m in lifts})
    prim=[];sat=[];records=[]
    for m in reps:
        ids=list(bits(m));g=0
        for c in combinations(ids,4):
            g=gcd(g,abs(det(tuple(ts[i]for i in c))))
            if g==1:break
        if g!=1:records.append({'mask':m,'column_index':g});continue
        prim.append(m)
        rs=[[r['relation'][i]for i in ids]for r in d['original_relations']if any(not(f&~m)for f in r['face_masks'])]
        diag=[abs(int(v))for v in smith_normal_form(Matrix(rs),domain=ZZ).diagonal()if v]
        assert len(diag)==len(ids)-4
        records.append({'mask':m,'column_index':g,'relation_smith':diag})
        if all(v==1 for v in diag):sat.append(m)
    out={'orbits':reps,'primitive':prim,'saturated':sat,'checks':records,'status':'Only necessary integral support conditions, geometry not implied.'}
    (root/'stage3.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'orbits':len(reps),'primitive':len(prim),'saturated':len(sat),'sizes':dict(Counter(m.bit_count()for m in sat))}))
    for m in sat[:4]:print(m,[ts[i]for i in bits(m)])
if __name__=='__main__':main()
