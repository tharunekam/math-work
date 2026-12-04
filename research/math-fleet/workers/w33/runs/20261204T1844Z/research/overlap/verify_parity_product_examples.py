"""Independent small examples for the parity-product defect formula.

This verifies explicit products and sharpness of the uncolored-edge bound;
the general algebraic proof is in parity-product-defect.md.
"""
from itertools import combinations
from collections import Counter
from datetime import datetime,timezone
from pathlib import Path
from hashlib import sha256
import json

ROOT=Path(__file__).resolve().parent

def stats(n,E):
    E={tuple(sorted(e))for e in E};N=1<<n
    assert all(0<=x<y<N and(x^y).bit_count()==1 for x,y in E)
    sq=Counter()
    for i,j in combinations(range(n),2):
        for v in range(N):
            if v&((1<<i)|(1<<j)):continue
            a,b,c,d=v,v^(1<<i),v^(1<<j),v^(1<<i)^(1<<j)
            face={(a,b),(a,c),(b,d),(c,d)}
            kept=face&E
            assert len(kept)<4
            key='opposite_two'if len(kept)==2 and len({v for e in kept for v in e})==4 else str(len(kept))
            sq[key]+=1
    degrees=[sum(v in e for e in E)for v in range(N)]
    D=sq['0']-sq['opposite_two']
    assert sum(d*d for d in degrees)==2*n*len(E)-2*sum(sq.values())+2*D
    return {'dimension':n,'vertices':N,'edges':len(E),'D':D,
            'squares':dict(sq),'degrees':dict(Counter(degrees))}

def product(k,A,B,r,K):
    N=1<<k;M=1<<r;F=set()
    for y in range(M):
        for a,b in A if y.bit_count()%2==0 else B:F.add((a+N*y,b+N*y))
    for x in range(N):
        for a,b in K:F.add((x+N*a,x+N*b))
    return F

A={(0,2),(2,3),(1,3),(2,6),(4,6)}
B={(0,4),(4,5),(1,5),(3,7),(5,7),(6,7)}
assert not A&B
a=stats(3,A);b=stats(3,B)
R=3*8//2-len(A)-len(B)
assert R==1 and a['D']+b['D']==2==(3-1)*R

# Find a Boolean +2 eigenvector of the standard fully frustrated Q4 signing.
# Only this tiny base construction is searched. The resulting explicit edge
# set and every product are checked by direct coordinate-square enumeration.
u=None
for mask in range(1<<15):
    candidate=[1]+[1 if(mask>>(i-1))&1 else -1 for i in range(1,16)]
    if all(sum((1 if(x>>(i+1)).bit_count()%2==0 else -1)*candidate[x^(1<<i)]
               for i in range(4))==2*candidate[x]for x in range(16)):
        u=candidate;break
assert u is not None
K4={(x,x^(1<<i))for x in range(16)for i in range(4)if not x&(1<<i)
    and(1 if(x>>(i+1)).bit_count()%2==0 else -1)*u[x]*u[x^(1<<i)]==1}
assert stats(4,K4)['degrees']=={3:16}

results=[]
for r,K in [(1,{(0,1)}),(4,K4)]:
    ks=stats(r,K);f=stats(3+r,product(3,A,B,r,K));M=1<<r
    predicted=M//2*(a['D']+b['D'])+8*ks['D']-R*(2*len(K)-r*M//2)
    assert f['D']==predicted
    assert f['edges']==M//2*(len(A)+len(B))+8*len(K)
    results.append({'vertical':ks,'product':f,'formula_D':predicted})
assert [x['product']['D']for x in results]==[1,0]
receipt={'verified_at_utc':datetime.now(timezone.utc).isoformat(),
         'command':'python3 w33-research/overlap/verify_parity_product_examples.py',
         'verifier_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
         'horizontal_A':{'edges':sorted(A),'stats':a},
         'horizontal_B':{'edges':sorted(B),'stats':b},
         'uncolored_edges':[(0,1)],'q4_vertical_edges':sorted(K4),
         'examples':results,'general_lemma_is_proved_in_note_not_by_examples':True,
         'full_erdos86_proof_claim':False,'exit_status':0}
(ROOT/'parity-product-verification-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'horizontal_D_sum':a['D']+b['D'],'uncolored_edges':R,'products':results,'exit_status':0},indent=2))
