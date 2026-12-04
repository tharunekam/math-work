"""Independent equality-pattern witnesses, cyclic subpatterns and pivoted Gram test."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,permutations
from pathlib import Path
import concurrent.futures,json
import sympy as s

R=Path('research/ten_point_cores');allrows=json.loads((R/'reconstructed.json').read_text())

def matrix(r):
    if 'points' not in r:return r['matrix']
    def norm(p,q):x=p[0]-q[0];y=p[1]-q[1];return x*x+x*y+y*y
    return [[norm(p,q) for q in r['points']] for p in r['points']]

def obstruction(M):
    for i,j in combinations(range(len(M)),2):
        eq=[k for k in range(len(M)) if k not in (i,j) and M[k][i]==M[k][j]]
        if len(eq)>=3:return [[i,j],eq[:3]]

def cyclic(M,m,inds,labels):
    if m-3*(m-len(inds))<3:return False
    seen={}
    for i,j in combinations(range(len(inds)),2):
        d=(inds[i]-inds[j])%m;d=min(d,m-d);c=M[labels[i]][labels[j]]
        if d in seen and seen[d]!=c:return False
        seen[d]=c
    return True

def gram(input):
    row_index,r=input;coords=r['points'];M=matrix(r);C=sorted(set(x for v in M for x in v)-{0});v=s.symbols('y:'+str(len(C)-1));ref={**dict(zip(C[:-1],v)),C[-1]:s.S(1),0:s.S(0)}
    def delta(i,j):return ref[M[i][j]]
    def col(a,b,c):return (b[0]-a[0])*(c[1]-a[1])==(b[1]-a[1])*(c[0]-a[0])
    a,b,c=next((i,j,k) for i,j,k in combinations(range(10),3) if col(coords[i],coords[j],coords[k]))
    def inner(i,j):return delta(a,i)+delta(a,j)-delta(i,j)
    A,B,C=inner(b,b),inner(b,c),inner(c,c);D=s.expand(A*C-B*B);rem=[i for i in range(10) if i not in (a,b,c)];eq=[]
    for i,j in combinations_with_replacement(rem,2):
        H=D*inner(i,j)-(C*inner(b,i)*inner(b,j)-B*(inner(b,i)*inner(c,j)+inner(c,i)*inner(b,j))+A*inner(c,i)*inner(c,j));H=s.expand(H)
        if H!=0 and H not in eq:eq.append(H)
    z=s.Symbol('inv');g=s.groebner(eq+[D*z-1],z,*reversed(v),order='grevlex',domain=s.QQ)
    why='unit' if any(f.as_expr()==1 for f in g.polys) else next(('zero_'+str(t) for t in v if g.reduce(t)[1]==0),'pending')
    return {'row':row_index,'base_triangle':[a,b,c],'equations_beyond_pivot':len(eq),'reason':why}

def run():
    rows=[];res=[]
    for k,r in enumerate(allrows):
        M=matrix(r)
        if 'points' in r:
            oc=obstruction(M)
            if oc:rows.append({'row':k,'kind':'perpendicular_bisector','witness':oc})
            else:res.append((k,r))
        elif 'regular_order'in r:
            vert=r['vertices'];assert len(vert)>=9 and cyclic(M,r['regular_order'],vert,list(range(len(vert))));rows.append({'row':k,'kind':'at_least_nine_cocircular','m':r['regular_order'],'n':len(vert)})
        else:
            n=5 if r['family']=='two_concentric_pentagons' else 4
            tids=next(I for I in permutations(range(10),n) if cyclic(M,n,list(range(n)),I));rows.append({'row':k,'kind':'regular_seed','order':n,'vertices':tids})
    with concurrent.futures.ProcessPoolExecutor(max_workers=2) as pool:gd=list(pool.map(gram,res))
    assert not any(t['reason']=='pending' for t in gd)
    return {'total':len(rows)+len(gd),'types':dict(Counter(t['kind'] for t in rows)),'easy':rows,'pivoted_gram':gd}


if __name__=='__main__':print(json.dumps(run(),indent=2))
