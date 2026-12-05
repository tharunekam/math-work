"""Bounded marked-point group sums and all 2-torsion on the first family fibers / six exceptional curves."""
import itertools, json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

here=Path(__file__).resolve().parent
def check(a,b,c,marks,R):
    A=a+b+c; B=a*b+a*c+b*c; C=a*b*c
    def F(x): return (a*x+1)*(b*x+1)*(c*x+1)
    def add(P,Q_):
        if P is None: return Q_
        if Q_ is None: return P
        u,y=P; v,z=Q_
        if u==v:
            if z==-y:return None
            assert z==y
            m=(3*u*u+2*B*u+A*C)/(2*y)
        else:m=(y-z)/(u-v)
        h=m*m-B-u-v
        return h,-y+m*(u-h)
    def neg(P):return (P[0],-P[1]) if P is not None else None
    base=[0]+sorted(marks)
    seq=[]
    for x in base:
        y=isqrt(F(x)); assert y*y==F(x)
        p=(Q(C*x),Q(C*y)); powers=[None]
        for _ in range(R):powers.append(add(powers[-1],p))
        seq.append({i:powers[i] if i>=0 else neg(powers[-i]) for i in range(-R,R+1)})
    torsion=[None]+[(Q(-C//d),Q(0)) for d in (a,b,c)]
    finite=set(); word_count=0; plus={}
    for word in itertools.product(range(-R,R+1),repeat=len(base)):
        if sum(abs(v) for v in word)>R or next((v for v in word if v!=0),1)<0:continue
        ptr=None
        for i,v in enumerate(word):ptr=add(ptr,seq[i][v])
        word_count+=1
        for which,t in enumerate(torsion):
            point=add(ptr,t)
            if point is None:continue
            u,y=point; assert y*y==u**3+B*u**2+A*C*u+C*C
            finite.add(u)
            x=u/C
            if x.denominator==1 and x>0:
                xx=x.numerator
                yy=isqrt(F(xx)); assert yy**2==F(xx) and abs(y)==C*yy
                if xx not in base:
                    plus.setdefault(xx,{'x':xx,'y':yy,'word':word,'torsion_index':which})
    return dict(abc=[a,b,c],marks=sorted(marks),radius=R,word_vectors_mod_sign=word_count,
                distinct_finite_x=len(finite),extra_sorted=[plus[i] for i in sorted(plus)])
def main():
    cases={}
    for z in json.loads((here/'rational.json').read_text())['hits']:
        cases[tuple(z[k] for k in ('a','b','c'))]=z['marks']
    for s in range(2,27):
        t=2*s*s-1; cases[(t-1,2*t-1,2*t*t-1)]=[1,2*t+1]
    rows=[check(*abc,marks,5) for abc,marks in sorted(cases.items())]
    out=dict(domain='all six exact rational-exceptional fibers plus s=2..26 of explicit family, deduplicated; all integral vector sums of 0,x,X with L1<=5, all 4 rational 2-torsion translations',curve_count=len(rows),new_count=sum(len(t['extra_sorted']) for t in rows),rows=rows)
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
