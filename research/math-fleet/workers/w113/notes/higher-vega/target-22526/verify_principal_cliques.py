"""Verify the original physical lottery and the reduced principal systems."""
import json
from itertools import combinations
from pathlib import Path

from verify_strict_joins import adjacent, decode

HERE=Path(__file__).resolve().parent

def sign_solution(Q,I):
    """Use Bareiss and integer back-substitution for Q_I x = -1."""
    m=len(I)
    a=[[Q[i][j] for j in I]+[-1] for i in I]
    old=1
    for k in range(m-1):
        pivot=next((r for r in range(k,m) if a[r][k]),None)
        if pivot is None:return None
        a[k],a[pivot]=a[pivot],a[k]
        d=a[k][k]
        for i in range(k+1,m):
            f=a[i][k]
            for j in range(k+1,m+1):
                z=d*a[i][j]-f*a[k][j]
                v,rem=divmod(z,old)
                assert rem==0
                a[i][j]=v
            a[i][k]=0
        old=d
    scale=a[-1][-2]
    if not scale:return None
    x=[0]*m
    for i in range(m-1,-1,-1):
        value=scale*a[i][-1]-sum(a[i][j]*x[j] for j in range(i+1,m))
        x[i],rem=divmod(value,a[i][i])
        assert rem==0
    return all(v*scale>0 for v in x)

def run():
    d=json.loads((HERE/'principal-clique-physical-example.json').read_text())
    assert d['flag']==34 and d['base']==[53,54] and d['path']=='/47/49/56'
    V=d['rays'];sites=d['sites'];n=len(V)
    assert d['portfolio']['method']=='principal-cliques' and d['portfolio']['n']==n
    neigh=[[j for j,y in enumerate(sites) if adjacent(x,y)] for x in sites]
    Q=[[0]*n for _ in V];S=list(map(sum,V));terms=d['portfolio']['terms']
    for t in terms:
        a=int(t['weight']);assert a>0
        Y=[decode(v,c) for v,c in zip(V,t['endpoint'],strict=True)]
        D=[[sum(y[k] for k in nb) for nb in neigh] for y in Y]
        for i in range(n):
            for j in range(n):
                Q[i][j]+=a*(4*S[i]*S[j]-25*sum(x*y for x,y in zip(Y[i],D[j])))
    assert Q==list(map(list,zip(*Q)))
    assert all(Q[i][i]>=0 and (Q[i][i]>0 or min(Q[i])>=0) for i in range(n))
    unseen=set(range(n));components=[]
    while unseen:
        i=unseen.pop();block=[i]
        for i in block:
            fresh={j for j in unseen if Q[i][j]<0}
            block.extend(sorted(fresh));unseen.difference_update(fresh)
        if len(block)>1:components.append(block)
    def compatible(i,j):
        return Q[i][j]<0 or Q[i][j]**2<Q[i][i]*Q[j][j]
    cliques=[]
    for block in components:
        # Exhaust all cliques in increasing order, then retain the inclusion-maximal ones.
        found=[]
        def visit(tail,remaining):
            if len(tail)>=2:found.append(frozenset(tail))
            for k,i in enumerate(remaining):
                visit(tail+[i],[j for j in remaining[k+1:] if compatible(i,j)])
        visit([],sorted(block))
        maxes=[]
        for z in sorted(found,key=len,reverse=True):
            if not any(z<=b for b in maxes):maxes.append(z)
        cliques.extend(maxes)
    subs={I for C in cliques for k in range(1,len(C)+1) for I in combinations(sorted(C),k)}
    screened=singular=checked=0
    for I in subs:
        if any(all(Q[i][j]>=0 for j in I) for i in I):
            screened+=1;continue
        yes=sign_solution(Q,I)
        if yes is None:singular+=1;continue
        assert not yes
        checked+=1
    return {'physical_rays':n,'physical_tables':len(terms),'exact_quadratic_coefficients':n*(n+1)//2,
        'negative_pairs':sum(Q[i][j]<0 for i in range(n) for j in range(i)),
        'nontrivial_negative_component_sizes':sorted(map(len,components),reverse=True),
        'maximal_compatible_clique_sizes':sorted(map(len,cliques),reverse=True),
        'unique_principal_supports':len(subs),'row_screened':screened,'singular':singular,
        'nonsingular_checked':checked,'copositive':True}
if __name__=='__main__':print(json.dumps(run(),indent=2))
