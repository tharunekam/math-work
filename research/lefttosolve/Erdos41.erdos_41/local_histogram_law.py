"""Exact integer tests for nonlinear observables of weighted physical B_h histograms."""
from collections import Counter,defaultdict
from itertools import permutations,product,combinations_with_replacement
from math import factorial,prod
from pathlib import Path
import hashlib,json

def row_ok(row,h):
    sums=[sum(t) for t in combinations_with_replacement(row,h)]
    return len(set(sums))==len(sums)

def weight(t):
    h=len(t)
    return (1, sum((j+1)*x for j,x in enumerate(t)), int(t[0]%3==1 and t[-1]%3==2), prod((a%7)-2 for a in t),int(all(x%2 for x in t)))

def observables(v):
    a,b,c,d,e=v
    return (a,b,c,d,e,a*a,b*c-a*d,c*d,d**3,(b+c)**2-(b-c)**2,int(c>0),int(a!=0 and b%5==2))

def test(row,h):
    if not row_ok(row,h):return None
    perms=list(permutations(range(h)));d=factorial(h)
    hist=defaultdict(lambda:[0]*5);rhs=defaultdict(lambda:[0]*12)
    for tup in product(row,repeat=h):
        s=sum(tup)
        for j,x in enumerate(weight(tup)):hist[s][j]+=x
        m=prod(factorial(n) for n in Counter(tup).values())
        sym=[0]*5
        for perm in perms:
            for j,x in enumerate(weight(tuple(tup[i] for i in perm))):sym[j]+=x
        assert all(z%m==0 for z in sym)
        for j,x in enumerate(observables([z//m for z in sym])):rhs[s][j]+=m*x
    for s,v in hist.items():assert [d*x for x in observables(v)]==rhs[s]
    if h==3:
        counts={s:v[0] for s,v in hist.items()}
        assert set(counts.values())<={1,3,6}
        assert sum(6*r-r*r for r in counts.values())==9*len(row)**2-4*len(row)
        colors={x:i%3 for i,x in enumerate(row)}
        disjoint=Counter(sum(t) for t in product(row,repeat=3) if tuple(colors[x] for x in t)==(0,1,2))
        assert all(c==1 for c in disjoint.values())
    return len(hist)*12

def main():
    rows=[(0,1,4,14,33,54),(0,1,4,26,38,83,126),(0,6,14,23,47,68,120),(0,1,4,27,38,59),(0,3,8,26,43,107)]
    for h in (2,3,4):
        rows+= [tuple((h+2)**j for j in range(n)) for n in range(1,7)]
    cases=identities=0;orders=Counter()
    for row in sorted(set(rows)):
        for h in (2,3,4):
            count=test(row,h)
            if count is not None:
                cases+=1;identities+=count;orders[h]+=1
    print(json.dumps({'pass':True,'cases':cases,'testsByOrder':orders,'individualLocalIdentities':identities,'rolesPerTuple':5,'nonlinearTests':12,'fileSha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},indent=2))
if __name__=='__main__':main()
