"""Independent signed incidence, torsion, fixed-apex and actual dual regression checks."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

def boundary(s):
    return {s[:i]+s[i+1:]:(-1)**i for i in range(len(s))}
def close(fs):
    return {g for f in fs for k in range(0,len(f)+1) for g in combinations(f,k)}
def level(K,n):
    return sorted(s for s in K if len(s)==n)
def matrix(rows,cols):
    cs=[boundary(t) for t in cols]
    return [[c.get(s,0) for c in cs] for s in rows]
def colvectors(rows,cols):
    return [[v.get(s,0) for s in rows] for v in map(boundary,cols)]
def reduced_candidate(v,basis,p):
    x=[a%p for a in v]
    for k,b in sorted(basis.items()):
        a=x[k]
        if a:x=[(u-a*y)%p for u,y in zip(x,b)]
    ind=next((i for i,t in enumerate(x) if t),None)
    if ind is None:return None
    a=pow(x[ind],-1,p)
    return ind,[(t*a)%p for t in x]
def rank(vs,p):
    base={}
    for v in vs:
        q=reduced_candidate(v,base,p)
        if q:base[q[0]]=q[1]
    return len(base)
def choices(rows,cols,p,q):
    bases=[{},{}]; vs=colvectors(rows,cols); result=[]
    for f,v in zip(cols,vs):
        ex=[reduced_candidate(v,b,s) for b,s in zip(bases,[p,q])]
        if all(ex):
            result.append(f)
            for b,(k,x) in zip(bases,ex): b[k]=x
    assert len(result)==rank(vs,p)==rank(vs,q)
    return result
def acyclic(K,p):
    d=max(map(len,K))
    rk=[0]+[rank(colvectors(level(K,k-1),level(K,k)),p) for k in range(1,d+1)]+[0]
    return all(rk[k]+rk[k+1]==len(level(K,k)) for k in range(d+1))
def relative_homology_fixture():
    triangles=[tuple(int(k) for k in s) for s in ['012','013','024','035','045','125','134','145','234','235']]
    A=close([t+(6,) for t in triangles]); J=close([(6,)])
    tern=level(A-J,3);one=level(A-J,2);tops=level(A-J,4)
    E=Matrix(matrix(one,tern));Q=Matrix(matrix(tern,tops))
    red=[i for i,t in enumerate(tern) if 6 not in t]; blue=[i for i in range(len(tern)) if i not in red]
    assert E*Q==Matrix.zeros(len(one),len(tops))
    C=E[:,red]*Q[red,:]
    assert C==-E[:,blue]*Q[blue,:]
    snf=smith_normal_form(C,domain=ZZ)
    diag=[abs(int(x)) for x in snf.diagonal() if x]
    assert diag==[1]*9+[2]
    s={}
    for p in (2,3,5):
        f=lambda M:rank([list(map(int,M[:,i])) for i in range(M.cols)],p)
        s[str(p)]=[f(E),f(E[:,red]),f(E[:,blue]),f(C)]
    assert s=={'2':[15,9,15,9],'3':[15,10,15,10],'5':[15,10,15,10]}
    return {'complex':'cone on the six-vertex real projective plane; relative to the cone vertex','red':'base triangles','intersection_smith_factors':diag,'total_red_blue_interface_ranks':s}
def local_squares(j):
    sig=tuple(range(j+2)); tau=tuple(range(1,j+3))
    facets=[boundary(x) for x in [sig,tau]]
    F=sorted(set(facets[0])|set(facets[1])); R=sorted({r for f in F for r in boundary(f)})
    # d = Oriented lower coefficient times upper coefficient; hit each ridge with its two facets.
    bycol=[]
    for f in facets:
        bycol.append({r:[(F.index(g),b*boundary(g)[r]) for g,b in f.items() if r in boundary(g)] for r in R})
    ridgeparents=[[F.index(g) for g in F if r in boundary(g)] for r in R]
    t=((j+2)**2)//4
    # Three states per facet: red, blue, or omitted in J. All faces below omitted facets are deleted.
    # Extra ridge deletions can only remove nonzeros. Local orientations may vary by row and column signs.
    count=squares=maxnorm=0
    for S in product(range(3),repeat=len(F)):
        uv=[]
        for col in bycol:
            x=[]
            for a,parents in enumerate(ridgeparents):
                if any(S[k]==2 for k in parents):continue
                x.append(sum(c for i,c in col[R[a]] if S[i]==0))
            assert all(k in (-1,0,1) for k in x)
            norm=sum(k*k for k in x)
            assert norm<=t
            maxnorm=max(maxnorm,norm)
            uv.append(x)
        non=[u*v for u,v in zip(*uv) if u and v]
        assert len(set(non))<=1
        squares+=len(non)*(len(non)-1)//2
        count+=1
    return {'j':j,'states':count,'full_nonzero_squares':squares,'largest_column_norm_squared':maxnorm}
def fixture(n,m,p,q):
    V=tuple(range(m));Delta=close([V]); X=close([tuple(range(i,i+n+1)) for i in range(m-n)])
    assert all(acyclic(X,s) for s in [p,q])
    small={f for f in Delta if len(f)<=n}
    apex=[]
    for v in V:
        A={s for s in X if v not in s}
        J={tuple(k for k in s if k!=v) for s in X if v in s}
        rows,cols=level(A-J,n-1),level(A-J,n)
        chosen=choices(rows,cols,p,q)
        forced=[f for f in level(Delta-X,n) if v not in f]
        Y=X|small|close([tuple(sorted((*f,v))) for f in forced+chosen])
        assert all(acyclic(Y,s) for s in [p,q])
        assert all(v in f for f in Y-X if len(f)==n+1)
        apex.append([len(forced),len(chosen)])
    def dual(K):
        return {f for f in Delta if tuple(k for k in V if k not in f) not in K}
    j=m-n-2; K=dual(X)
    assert all(acyclic(K,s) for s in [p,q])
    tr=choices(level(K,j),level(K,j+1),p,q)
    T={f for f in K if len(f)<=j}|set(tr)
    Y=dual(T)
    assert X<=Y and small<=Y and max(map(len,Y))==n+1 and all(acyclic(Y,s) for s in [p,q])
    return {'n':n,'m':m,'primes':[p,q],'apices_forced_basis_counts':apex,'dual_j':j,'tree_j_faces':len(tr),'dual_top_faces':len(level(Y,n+1))}
if __name__=='__main__':
    result={'local_interfaces':[local_squares(j) for j in (1,2,3)],'torsion':relative_homology_fixture(),
        'actual_completions':[fixture(*args) for args in [(2,6,2,3),(2,7,2,5),(3,7,2,3),(3,8,2,5),(4,8,2,5),(4,9,2,5)]]}
    out=Path(__file__).parent/'verification.json'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))
