"""Project actual point Kummer squareclasses through St on the marked matchings."""
import ast
import json
import itertools
from functools import reduce
from operator import xor
from pathlib import Path
p=Path(__file__).resolve().parent
kid=p.parents[2]/'c'/'ratio2-controls'/'algebra.json'
K,Q,V,E=json.loads(kid.read_text())
import sys
halves='--halves' in sys.argv
if halves:
    for e in E:e[-1]=[]
    for line in (p/'halves.txt').read_text().splitlines():
        if line.startswith('COORD '):
            i,mask,cx,cy=ast.literal_eval(line[6:]);E[i-1][-1].append([mask,1,0,cx,cy])
pairs=list(itertools.combinations(range(6),2))
marks=[]
for a in pairs:
    more=sorted(set(range(6)).difference(a))
    for j in range(1,4):
        b=(more[0],more[j]);c=tuple(sorted(set(more).difference(b)))
        marks.append((a,tuple(sorted((b,c)))))
def fivecycle(perm):
    t=0
    while perm[t]==t and t<5:t+=1
    s=t;length=0
    while True:
        s=perm[s];length+=1
        if s==t:break
    return length==5
def image(P,M):
    d,v=M
    f=lambda a:tuple(sorted(P[j] for j in a))
    return f(d),tuple(sorted(f(a) for a in v))
images=[[marks.index(image(g,m)) for m in marks]
    for g in itertools.permutations(range(6)) if fivecycle(g)]
assert len(images)==144
def project(v):
    return [sum(v[g[j]] for g in images)%2 for j in range(45)]
def enc(v,r,p):
    den,cs=v
    return sum(c*pow(r,i,p) for i,c in enumerate(cs))*pow(den,-1,p)%p
def basis(vs):
    piv={};indices=[]
    for j,u in enumerate(vs):
        while u and (i:=u.bit_length()-1) in piv:u^=piv[i]
        if u:piv[u.bit_length()-1]=u;indices.append(j)
    return indices
full=[];projected=[];kept=[]
for line in (p/'splitroots.txt').read_text().splitlines():
    if not line.startswith('SPLIT '):continue
    l,R,F=ast.literal_eval(line[6:].replace('~',''));loc=[];locproj=[];ok=True
    fr={}
    for f in F:
        u,v,w=(enc(a,f,l) for a in Q)
        d=tuple(i for i,t in enumerate(R) if (u+t*v+t*t*w)%l==0)
        assert len(d)==2 and d not in fr
        fr[d]=f
    for idx,t0,de,q,g,ec,controls in E:
        for pn,pd,wy,xx,yy in controls:
            vals=[]
            for d,((k,m),(n,o)) in marks:
                f=fr[d];z=(R[k]*R[m]+R[n]*R[o])%l
                v3=enc(V[3],f,l);delta=enc(de,f,l)
                rr=-(z+t0*v3+2*t0*t0)*pow(delta,-1,l)%l
                a2,a4,a6=(enc(c,f,l) for c in ec)
                assert (rr**3+a2*rr**2+a4*rr+a6)%l==0
                s=pow((enc(xx,f,l)-rr)%l,(l-1)//2,l)
                if not s:ok=False
                vals.append(int(s==l-1))
            loc.append(sum(b<<i for i,b in enumerate(vals)))
            locproj.append(sum(b<<i for i,b in enumerate(project(vals))))
    if not ok:continue
    kept.append(l);full.append(loc);projected.append(locproj)
def subset(tables):
    columns=[sum(a<<(45*k) for k,a in enumerate(row)) for row in zip(*tables)]
    return basis(columns)
labels=[(e[0],c[0],c[1]) for e in E for c in e[-1]]
report=dict(control_labels=labels,good_split_primes=kept,full_kummer_independent_indices=subset(full),
    projected_independent_indices=subset(projected),squareclass_rows=projected)
print(len(labels),kept,subset(full),subset(projected))
(p/('kummer_halves.json' if halves else 'kummer_points.json')).write_text(json.dumps(report,indent=2)+'\n')
