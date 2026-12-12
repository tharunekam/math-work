"""Exact finite linear reconstruction certificate for SINGLE-VACANCY-KORN.md."""
import json
import sympy as sp

DIRS=((1,0),(0,1),(-1,1))
PROJ={(1,0):(2,1),(0,1):(1,2),(-1,1):(-1,1)}

def row(pts,x,y):
    d=(y[0]-x[0],y[1]-x[1])
    if d not in PROJ: return row(pts,y,x)
    v=[sp.S(0)]*(2*len(pts)); a,b=PROJ[d]
    def add(p,s):
        if p==(0,0) and p not in pts:
            for w in [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]: add(w,s/6)
        else:
            i=2*pts.index(p);v[i]+=s*a;v[i+1]+=s*b
    add(x,sp.S(-1));add(y,sp.S(1));return v

def reconstruct(pts,edges,missing):
    T=sp.Matrix([row(pts,x,y) for x,y in edges]); F=sp.Matrix([row(pts,x,y) for x,y in missing]);
    rank=len(T.T.rref()[1]); indices=T.T.rref()[1]; A=T[list(indices),:]
    # Choose independent rows, solve exactly, and verify the full reconstruction.
    C=(A.T.gauss_jordan_solve(F.T)[0]).T
    assert C*A==F
    return {'vertices':len(pts),'clean_edges':len(edges),'rank':rank,'target_edges':len(missing),'coefficient_square_sum':str(sum(c*c for c in C)), 'ceiling':int(sp.ceiling(sum(c*c for c in C)))}

A,B,C,D,E,F,G=(0,0),(1,0),(-1,1),(0,1),(1,1),(-1,2),(0,2)
far=[A,B,C,D,E,F,G]
# Translate by 3 to avoid the special origin-extension case.
shift=lambda p:(p[0]+3,p[1]);far=list(map(shift,far));tris=[(A,C,D),(C,D,F),(D,F,G),(D,G,E),(B,D,E)]
far_edges=sorted({tuple(sorted((shift(x),shift(y)))) for tri in tris for x,y in zip(tri,tri[1:]+tri[:1])})
far_result=reconstruct(far,far_edges,[(shift(A),shift(B))])
H=sorted((i,j) for i in range(-4,5) for j in range(-4,5) if max(abs(i),abs(j),abs(i+j))<=4 and (i,j)!=(0,0))
central=[]
for i,j in H:
    for d,k in zip(DIRS,(j,i,i+j)):
        y=(i+d[0],j+d[1])
        if k!=0 and y in H:central.append(((i,j),y))
missing=[((a*d[0],a*d[1]),((a+1)*d[0],(a+1)*d[1])) for d in DIRS for a in range(-2,3)]
central_result=reconstruct(H,central,missing)
assert far_result['rank']==2*len(far)-3 and central_result['rank']==2*len(H)-3
C_bound=1+100*far_result['ceiling']+central_result['ceiling']
print(json.dumps({'sympy':sp.__version__,'far':far_result,'central':central_result,'C_bound':C_bound,'rigidity_threshold_denominator':48*C_bound,'discrepancies':0},indent=2))
