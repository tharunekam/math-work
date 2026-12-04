"""Independent exact unit minors of the ten-column core, with no even axes."""
import datetime,hashlib,itertools,json,pathlib
root=pathlib.Path(__file__).parent
types=[(0,0,3),(0,1,-2),(0,1,2),(0,2,-1),(0,2,1),(0,3,0),(1,-1,-1),(1,-1,1),(1,1,-1),(1,1,1)]
patterns=[(2,7,8),(1,6,9)]
perms=[]
for p in itertools.permutations(range(3)):
    perms.append((p,(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))))
def d3(cols):return sum(s*cols[p[0]][0]*cols[p[1]][1]*cols[p[2]][2] for p,s in perms)
cofactors=[]
for choice in itertools.combinations(range(10),4):
    cols=[types[i] for i in choice]
    cofactors.append((choice,[(-1)**(3+k)*d3(cols[:k]+cols[k+1:]) for k in range(4)]))
options=[range(min(0,v[1]),max(0,v[1])+1) for v in types];options[5]=[1,2]
cases=[];bad=[];counts=[0,0]
for delta in itertools.product(*options):
    witnesses=[]
    for ids,cofs in cofactors:
        value=sum(delta[i]*c for i,c in zip(ids,cofs))
        if abs(value)==1:witnesses.append({'columns':ids,'determinant':value})
    for kind,(g,minus,plus) in enumerate(patterns):
        if -delta[minus]==delta[plus] or delta[g]-delta[minus]+delta[plus]!=delta[5]:continue
        counts[kind]+=1
        record={'kind':kind,'delta':delta,'unit_minors':len(witnesses),'witness':witnesses[0] if witnesses else None}
        cases.append(record)
        if not witnesses:bad.append(record)
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'scope':'Ten true norm-three types only, omitting every even-axis column. Delta is the signed component2 projection to one side of an actual ordinary-tree cut between two distinct rainbow edge nodes in a forced monochrome tetrahedron. Exact integer cofactor determinant evaluation.','types':types,'forced_tetra_patterns':patterns,'cases_per_pattern':counts,'bad_cases':bad,'witnesses':cases}
(root/'rainbow-core-receipt.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'cases_per_pattern':counts,'bad_cases':len(bad),'minimum_unit_minors':min(c['unit_minors'] for c in cases),'receipt_sha256':hashlib.sha256((root/'rainbow-core-receipt.json').read_bytes()).hexdigest()}))
