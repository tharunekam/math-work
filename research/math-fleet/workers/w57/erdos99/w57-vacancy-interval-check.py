"""Exact row-interval matrix for compact infinitesimal triangular-lattice flexes.
No numerical tolerances. Modular full column rank certifies rational full rank.
"""
from collections import defaultdict
from itertools import combinations
import json,sys,time
P=1000003
D=((1,0),(0,1),(-1,1))
B2=tuple((i,j) for i in range(-2,3) for j in range(-2,3) if max(abs(i),abs(j),abs(i+j))==2)
def norm(p):return max(abs(p[0]),abs(p[1]),abs(p[0]+p[1]))
def canon(v):
    a,b=min(v);return tuple(sorted((i-a,j-b) for i,j in v))
def grow(S):
    return {canon((*v,(a,b))) for v in S for i,j in v for x,y in B2 for a,b in [(i+x,j+y)] if all(norm((a-c,b-d))>=2 for c,d in v)}
def matrix(V):
    rows=defaultdict(dict);cols=[]
    for d in range(3):
        lines=defaultdict(list)
        for i,j in V:
            l,t=((j,i),(i,j),(i+j,j))[d];lines[l].append(t)
        for l,ts in sorted(lines.items()):
            ts.sort()
            for a,b in zip(ts,ts[1:]):
                if b<=a+1:continue
                k=len(cols);cols.append((d,l,a,b))
                for t in range(a+1,b):
                    p=((t,l),(l,t),(l-t,t))[d]
                    rows[p][k]=(1,-1,1)[d]
    return cols,rows
def rank(rows):
    piv={}
    for row in rows:
        r={k:v%P for k,v in row.items() if v}
        while r:
            k=min(r);f=r[k]
            if k not in piv:
                z=pow(f,-1,P);piv[k]={i:v*z%P for i,v in r.items()};break
            for i,v in piv[k].items():
                z=(r.get(i,0)-f*v)%P
                if z:r[i]=z
                elif i in r:del r[i]
    return len(piv)
def patch_rank(V):
    B=((i,j) for i in range(-2,3) for j in range(-2,3) if norm((i,j))<=2)
    B=tuple(B)
    H=sorted({(i+x,j+y) for i,j in V for x,y in B}-set(V))
    idx={p:i for i,p in enumerate(H)};rows=[]
    for (x,y),i in idx.items():
        for a,b in D:
            j=idx.get((x+a,y+b))
            if j is None:continue
            c,d=2*a+b,a+2*b
            rows.append({2*i:-c,2*i+1:-d,2*j:c,2*j+1:d})
    return len(H),rank(rows)
def main():
    S={((0,0),)};stats=[]
    for k in range(1,int(sys.argv[1])+1):
        if k>1:S=grow(S)
        bad=[];maxcol=0;patch_bad=[]
        for v in sorted(S):
            c,r=matrix(v);rk=rank(r.values());maxcol=max(maxcol,len(c))
            if k<=5:
                n,pr=patch_rank(v)
                if pr!=2*n-3:patch_bad.append(v)
            if rk!=len(c):bad.append({'vacancies':v,'columns':c,'rank_mod_p':rk})
        stats.append({'size':k,'translation_classes':len(S),'full_column_rank':len(S)-len(bad),'nonfull_modular':len(bad),'max_columns':maxcol,'first_nonfull':bad[:1],'radius_two_patch_nonfull':len(patch_bad) if k<=5 else None})
        print(k,len(S),len(bad),maxcol,len(patch_bad) if k<=5 else None,flush=True)
        if bad:
            import sympy as sp
            v=bad[0]['vacancies'];c,r=matrix(v);A=sp.Matrix([[row.get(i,0) for i in range(len(c))] for row in r.values()]);basis=A.nullspace();assert basis
            stats[-1]['exact_null_vector']=[str(x) for x in basis[0]]
            # Independently check each occupied unit edge incident to the support.
            proj={p:[0,0,0] for p in r}
            for p,row in r.items():
                for j in row:proj[p][c[j][0]]=basis[0][j]
            # u=(a,b) in 60-degree coordinates, e1.u=a+b/2, e2.u=a/2+b.
            U={p:((4*x-2*y)/3,(4*y-2*x)/3) for p,(x,y,z) in proj.items() if x or y}
            V=set(map(tuple,v));checked=0;strict=0
            for (i,j),(a,b) in U.items():
                for x,y in (*D,*tuple((-x,-y) for x,y in D)):
                    q=(i+x,j+y)
                    if q in V:continue
                    A,B=U.get(q,(0,0));da,db=A-a,B-b
                    assert (2*x+y)*da+(x+2*y)*db==0
                    checked+=1;strict+=bool(da or db)
            stats[-1]['explicit_support']=[list(p)+list(map(str,u)) for p,u in sorted(U.items())]
            stats[-1]['occupied_incident_edge_tests']=checked
            stats[-1]['strict_incident_edge_tests']=strict
            break
    result={'prime':P,'python':sys.version,'results':stats,'scope':'Finite row-interval flex classification. Nonfull modular ranks alone do not prove real flexibility; first example checked over Q.'}
    with open('/mnt/data/w57-vacancy-interval-check.json','w') as f:json.dump(result,f,indent=2)
if __name__=='__main__':main()
