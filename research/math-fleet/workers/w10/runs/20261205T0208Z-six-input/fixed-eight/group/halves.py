"""First 2-division of every subset sum, with both signed lifts found by torsion."""
from fractions import Fraction as F
from itertools import product
from math import gcd,isqrt,lcm
from pathlib import Path
import json

def add(p,q,A,B):
    if p is None:return q
    if q is None:return p
    x,y=p;u,v=q
    if x==u:
        if y==-v:return None
        m=(3*x*x+2*A*x+B)/(2*y)
    else:m=(v-y)/(u-x)
    a=m*m-A-x-u
    return a,m*(x-a)-y

def neg(p):
    return (p[0],-p[1]) if p else None

def sqrtq(f):
    if f<0:return None
    a,b=isqrt(f.numerator),isqrt(f.denominator)
    return F(a,b) if a*a==f.numerator and b*b==f.denominator else None

def make(row,control):
    t,c=row['t'],row['c'];C=8*c;A=8+9*c;B=C*(9+c)
    roots=list(map(F,[-8,-c,-8*c]));tors=[None]+[(e,F(0)) for e in roots]
    marks=[0]+row['marks']+([666] if control else [])
    G=[(F(C*x),F(C*isqrt((1+x)*(1+8*x)*(1+c*x)))) for x in marks]
    def add2(p,q):
        return add(p,q,A,B)
    def orb(p):
        return frozenset((v[0] if v is not None else None) for T in tors if (v:=add2(p,T)) is not False)
    known={orb(p) for p in [None,*G]}
    for p in G:
        for q in G:
            known.add(orb(add2(p,q)));known.add(orb(add2(p,neg(q))))
    # Q/2 is well defined up to translation by E[2]. Exhaust all binary
    # subset sums including two independent generators of E[2].
    inds=[(*p,) for p in G]+tors[1:3]
    sums=[None]
    for p in inds:sums += [add2(q,p) for q in sums]
    classes=[];basis={};extra=[];halves=[]
    for mask,p in enumerate(sums[1:],1):
        if p is None:continue
        u,v=p
        rs=[sqrtq(u-e) for e in roots]
        if any(r is None for r in rs):continue
        a,b,e=rs
        if a*b*e!=-v:a=-a
        assert a*b*e==-v
        w=a*b+a*e+b*e
        q=(u+w,-v-(a+b+e)*w)
        assert add2(q,q)==p
        # Choose the smallest-height representative to keep scaled inputs small.
        options=[point for T in tors if (point:=add2(q,T))]
        q=min(options,key=lambda q:(max(q[0].numerator.bit_length(),q[0].denominator.bit_length()),abs(q[0])))
        sig=orb(q);classes.append(mask)
        m=mask
        for i in sorted(basis,reverse=True):
            if m>>i&1:m^=basis[i]
        if m==0:continue
        basis[m.bit_length()-1]=m
        if sig in known:continue
        known.add(sig);extra.append(q);halves.append([mask,str(q[0]),str(q[1])])
    # A skipped infinity subset has trivial half cosets. A quotient of two
    # divisible lifts differs by an element of the original word group.
    extended=G+extra
    scale=lcm(*(isqrt(p[0].denominator) for p in extended))
    scaled=[]
    for x,y in extended:
        u=x*scale**2;v=y*scale**3
        assert u.denominator==v.denominator==1
        scaled.extend([u.numerator,v.numerator])
    receipt={'t':str(t),'control':control,'subset_masks':len(sums),'finite_divisible_masks':classes,'independent_masks':list(basis.values()),'halves':halves,'scale':str(scale),'generators':len(extended)}
    line=' '.join(str(z) for z in (t,scale,len(extended),*scaled))
    return receipt,line

if __name__=='__main__':
    out=Path(__file__).resolve().parent
    rows=[json.loads(s) for s in (out.parent/'small.jsonl').read_text().splitlines()]
    for ctrl,name in [(False,'all'),(True,'control')]:
        with (out/(name+'-division.jsonl')).open('w') as log,(out/(name+'-division.tsv')).open('w') as inp:
            for row in rows:
                if ctrl and row['t']!=3771:continue
                r,s=make(row,ctrl);log.write(json.dumps(r,separators=(',',':'))+'\n');inp.write(s+'\n')
