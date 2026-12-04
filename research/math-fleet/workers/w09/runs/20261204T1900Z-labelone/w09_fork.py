exec(open('/tmp/w09_labelone.py').read().split('# Central label-one')[0])
from time import monotonic
start=monotonic()
central=bridge(0,2,1,1)
def side(p,sign,arity):
    result=[]
    branches=[(l,e,t,p+2*e*l) for l,e,t in product(range(2,9),(-1,1),(-1,1)) if p+2*e*l not in (0,2)]
    for bs in combinations(branches,arity):
        if len({b[3] for b in bs})!=arity:continue
        edges=[bridge(p,q,l,t) for l,e,t,q in bs]
        if not valid([central]+edges):continue
        w=F(sign)-sum((F(t,l) for l,e,t,q in bs),F(0))
        choices=[corr[-w]]+[corr[-F(t,l)] for l,e,t,q in bs]
        if not all(choices):continue
        for ds in product(*choices):
            es=edges+[hh(z,d) for z,ls in zip([p]+[b[3] for b in bs],ds) for d in ls]
            if len(es)>10 or not valid([central]+es):continue
            result.append((tuple(es),frozenset(b[3] for b in bs)))
    return result
L1=side(0,-1,1);R1=side(2,1,1);L2=side(0,-1,2);R2=side(2,1,2)
print('SIDE',list(map(len,[L1,R1,L2,R2])),flush=True)
found=set();count=0
for L,R in [(L1,R2),(L2,R1),(L2,R2)]:
 for a,pa in L:
  for b,pb in R:
   if pa&pb:continue
   es=[central]+list(a)+list(b)
   if len(es)>12 or not valid(es):continue
   row=normalize(es)
   if max(v for e in row for v in e if v>=0)>72:continue
   assert exact(row)
   found.add(row)
print('FOUND',len(found),monotonic()-start,flush=True)
# Minimality via locally primitive pole corrections => connected pole graph. Use independent subset checks for shortest examples.
minimal=[]
for row in sorted(found,key=lambda e:(len(e),max(v for a in e for v in a),e)):
    if len(minimal)>=100:break
    if any(exact(s) for k in range(1,len(row)) for s in combinations(row,k)):continue
    minimal.append(row)
print(json.dumps(dict(found=len(found),checked_minimal=len(minimal),shortest=minimal[:5],rows=minimal),indent=2))
