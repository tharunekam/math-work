"""Independent Selmer upper bounds and reduction characters for the chosen total-one row."""
from fractions import Fraction as F
from pathlib import Path
from math import gcd
from itertools import combinations
from sympy import Matrix,primerange,integer_nthroot
import hashlib,json,sys
from product import add,raw_group,groups,row
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from fixed_ratio_selmer import certificate
base=Path(__file__).resolve().parent
def mul(G,n,p):
    out=None
    while n:
        if n%2:out=add(out,G,p)
        G=add(G,G,p);n//=2
    return out
def rank5(A):
    A=[r[:] for r in A];k=0
    for j in range(len(A[0])):
        h=next((u for u in range(k,len(A)) if A[u][j]%5),None)
        if h is None:continue
        A[k],A[h]=A[h],A[k];A[k]=[(pow(A[k][j],-1,5)*x)%5 for x in A[k]]
        for u in range(k+1,len(A)):
            a=A[u][j];A[u]=[(x-a*y)%5 for x,y in zip(A[u],A[k])]
        k+=1
    return k
certs=[]
for i,g in enumerate(groups):
    d=g['d'];R=g['rank'];A=[];qs=[]
    c=certificate(d)
    assert c['rank_upper_bound']==R,(c['rank_upper_bound'],R)
    for z in primerange(11,120000):
        q=int(z)
        if q%3!=2 or (q+1)%5 or (q+1)%25==0 or d%q==0:continue
        if any(F(x).denominator%q==0 for G in g['basis_candidates'] for x in G):continue
        G=raw_group(i,q);v=[mul(P,(q+1)//5,q) for P in G]
        nz=next((P for P in v if P is not None),None)
        if nz is None:continue
        h=[mul(nz,j,q) for j in range(5)]
        assert len(set(h))==5 and mul(nz,5,q) is None
        v=[h.index(P) for P in v];tmp=A+[v]
        if rank5(tmp)>len(A):A=tmp;qs.append(q)
        if len(A)==R:break
    assert int(Matrix(A).det())%5
    certs.append({'axis':str(row[i]),'rank_upper':c,'rank_lower':R,'inert_character_primes':qs,'mod5_rows':A,'det_mod5':int(Matrix(A).det())%5})
cat=Path(sys.argv[1]);data=[]
for line in cat.read_text().splitlines():
    D,a,b,c,q=map(int,line.split())
    assert 0<a<b<c<=2500 and 0<q<=2500 and gcd(gcd(a,b),gcd(c,q))==1
    assert a**3+b**3+c**3==D*q**3
    data.append((D,a,b,c,q))
assert len(data)==len(set(data))
H=49;small={tuple(t) for t in data if max(t[1:])<=H};ds=sorted({t[0] for t in data});brute=set()
cubes={n**3:n for n in range(1,H+1)}
for a,b,c in combinations(range(1,H+1),3):
    s=a**3+b**3+c**3
    for D in ds:
        if s%D==0 and (q:=cubes.get(s//D)) and gcd(gcd(a,b),gcd(c,q))==1:brute.add((D,a,b,c,q))
assert small==brute
outputs=[json.loads(p.read_text()) for p in sorted(base.glob('product_*.json'))]
assert len(outputs)==3 and all(o['exact_survivors']==2 and o['exact_reasons']=={'not positive':2} and not o['complete_witnesses'] for o in outputs)
assert all(t.get('globally_distinct')==False for o in outputs for t in o['exact_survivor_details'])
out={'scope':'Ordinary independent rank and arithmetic checks, not a solution of the full square', 'catalog_sha256':hashlib.sha256(cat.read_bytes()).hexdigest(),'catalog_size':len(data),'totals':ds,'complete_brute_height_control':H,'brute_rows':len(brute),'chosen_axes':certs,'bounded_pair_tests_sum':sum(t['pairs_tested'] for t in outputs),'signed_repeating_survivor_orientations':6,'root_witness':None}
(base/'review.json').write_text(json.dumps(out,indent=2)+'\n')
print([(r['rank_lower'],r['det_mod5'],r['inert_character_primes']) for r in certs],len(brute),out['bounded_pair_tests_sum'])
