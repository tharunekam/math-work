"""Prove simultaneous square compatibility modulo every modulus on nine centered lines."""
from collections import deque
from fractions import Fraction
from math import gcd
from sympy.utilities.iterables import strongly_connected_components
from centered_residue import prepare


def branching_component(E):
    parts=strongly_connected_components((list(E),[(s,t) for s in E for t,c in E[s]]))
    candidates=[]
    for comp in parts:
        group=set(comp)
        if any(sum(t in group for t,c in E[s])>1 for s in group):
            candidates.append(group)
    assert len(candidates)==1
    return candidates[0]


def commutator_gcd(E,comp):
    root=min(comp)
    tree={root:(1,0)};todo=deque([root]);edges=[]
    while todo:
        s=todo.popleft();A,B=tree[s]
        for t,c in E[s]:
            if t not in comp:continue
            a,b=10*A,10*B+c
            if t not in tree:
                tree[t]=a,b;todo.append(t);continue
            d,e=tree[t]
            edges.append((a-d,b-e))
    det=0
    for i,(a,b) in enumerate(edges):
        for c,d in edges[i+1:]:
            det=gcd(det,a*d-c*b)
    assert det
    while det%2==0:det//=2
    while det%5==0:det//=5
    return root,det


def witness(seed,E,ends,root,D):
    squares={x*x%D for x in range(D)}
    prev={};todo=deque()
    for s,h in seed:
        start=s,h%D,s==root
        prev[start]=None;todo.append(start)
    while todo:
        z=todo.popleft();s,h,hit=z
        if hit and s in ends and s[0]%5 in (0,1) and (8*h+ends[s])%D in squares:
            path=[]
            while z is not None:
                path.append(str(z[0][0]));z=prev[z]
            return ''.join(reversed(path))
        for t,c in E[s]:
            zz=t,(10*h+c)%D,hit or t==root
            if zz not in prev:
                prev[zz]=z;todo.append(zz)
    raise RuntimeError('no common congruence witness')


if __name__=='__main__':
    import json
    out={}
    for x in '3/11 5/19 9/19 5/27 1/49 19/49 9/67 15/71 15/77'.split():
        f=Fraction(x);u,v=f.numerator,f.denominator;seed,E,ends=prepare(u,v)
        comp=branching_component(E);root,det=commutator_gcd(E,comp)
        w=witness(seed,E,ends,root,det)
        m=int(w);diff=int('0'+''.join(str(abs(int(a)-int(b))) for a,b in zip(w,w[1:])))
        assert 8*(v*v*diff-u*u*m)==u*u-v*v and m%5 in (0,1) and v%5
        z=(8*m+1)//(v*v);sq=next(b for b in range(det) if (b*b-z)%det==0)
        out[x]={'branch_states':len(comp),'anchor':root,'exceptional_modulus':det,'decimal_word':w,'square_root_residue':sq}
        print(x,'states',len(comp),'modulus',det,'witness digits',len(w),'root residue',sq,flush=True)
    with open('centered_all_moduli.json','w') as f:json.dump(out,f,indent=2);f.write('\n')
