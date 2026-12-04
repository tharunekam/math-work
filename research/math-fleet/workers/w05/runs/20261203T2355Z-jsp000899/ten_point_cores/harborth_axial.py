"""Exact discovery of ten-point patterns containing H8 with collinear additions."""
import sympy as s,json
from itertools import combinations,product
from pathlib import Path
from circular_patterns import invariant
base=Path(__file__).parent;h=s.sqrt(3);a=(h-1)/2;r=s.symbols('r',real=True)
seed=[(s.Integer(1),s.Integer(0)),(-s.Integer(1),s.Integer(0)),(s.Integer(0),s.Integer(1)),(s.Integer(0),-s.Integer(1))]+[(u*a,v*a)for u,v in product([-1,1],repeat=2)]
def dist(p,q):return s.expand((p[0]-q[0])**2+(p[1]-q[1])**2)
old=list(set(s.simplify(dist(p,q))for p,q in combinations(seed,2)))
knownrows=json.loads((base/'combined_with_pentagons.json').read_text());known={v['invariant']for v in knownrows};new=[];admissible=[];tested=0;axis_points=[]
for diagonal in [False,True]:
    q=(r,r if diagonal else s.Integer(0));pins=list(set(s.expand(dist(q,p))for p in seed))
    equations=[u-v for u in pins for v in old]+[u-v for u,v in combinations(pins,2)]
    roots=set()
    for eq in equations:
        for root in s.solve(eq,r):
            z=complex(root.evalf(40))
            if abs(z.imag)<1e-25 and z.real>1e-20:roots.add(s.simplify(root))
    for root in roots:
        F=s.QQ.algebraic_field(h,root);P=[tuple(F.from_sympy(v)for v in p)for p in seed];Q=(F.from_sympy(root),F.from_sympy(root)if diagonal else F.zero)
        def d(p,q):return (p[0]-q[0])**2+(p[1]-q[1])**2
        if Q in P:continue
        tested+=1
        vals=set(d(p,q)for p,q in combinations(P+[Q],2))
        if len(vals)>6:continue
        admissible.append({'diagonal':diagonal,'radius_parameter':str(root),'seed_plus_point_lengths':len(vals)})
        orbit=set()
        for x,y in [Q,Q[::-1]]:
            for u,v in product([-1,1],repeat=2):orbit.add((u*x,v*y))
        orbit.add((F.zero,F.zero))
        axis_points.extend(tuple(F.to_sympy(v) for v in q) for q in orbit)
        for T in orbit:
            if T==Q or T in P:continue
            pts=P+[Q,T];pal=[];m=[[0]*10 for _ in range(10)]
            for i in range(10):
                for j in range(i):
                    dd=d(pts[i],pts[j])
                    if dd not in pal:pal.append(dd)
                    m[i][j]=m[j][i]=pal.index(dd)+1
            if len(pal)>6:continue
            key=invariant(m)
            if key in known:continue
            known.add(key);new.append({'family':'harborth_with_axial_pair','extra_points':[[str(F.to_sympy(v))for v in q]for q in [Q,T]],'matrix':m,'palette':[str(F.to_sympy(v))for v in pal],'invariant':key})
groups={}
for q in axis_points:
    # Numerical grouping is discovery only; every emitted witness is checked exactly below.
    numeric=tuple(round(float(v.evalf()),11)for v in q)
    palette=tuple(sorted({round(float(v.evalf()),10)for v in old+[dist(q,p)for p in seed]}))
    groups.setdefault(palette,{})[numeric]=q
for group in groups.values():
    for q,t in combinations(group.values(),2):
        F=s.QQ.algebraic_field(h,*q,*t);pts=[tuple(F.from_sympy(v)for v in p)for p in seed+[q,t]]
        if len(set(pts))!=10:continue
        pal=[];m=[[0]*10 for _ in range(10)]
        for i in range(10):
            for j in range(i):
                dd=(pts[i][0]-pts[j][0])**2+(pts[i][1]-pts[j][1])**2
                if dd not in pal:pal.append(dd)
                m[i][j]=m[j][i]=pal.index(dd)+1
        if len(pal)>6:continue
        key=invariant(m)
        if key in known:continue
        known.add(key);new.append({'family':'harborth_with_axial_pair','extra_points':[[str(v)for v in p]for p in [q,t]],'matrix':m,'palette':[str(F.to_sympy(v))for v in pal],'invariant':key})
(base/'harborth_axial.json').write_text(json.dumps(new,indent=2)+'\n')
print(json.dumps({'tested':tested,'admissible_single_descriptions':admissible,'new_patterns':len(new),'total':len(knownrows)+len(new)},indent=2))
