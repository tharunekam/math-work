"""Exact rational completion of the two 60-bit thirteen-mark frontiers."""
from fractions import Fraction as F
from math import factorial
import json

rows=[[719777,31,9364442718208],[719777,31,4611695382870106112],[719777,31,2305852373656412160],[719777,31,1152930869049565184],[719777,31,576470116746141696],[719777,31,288239740594429952],[719777,31,144124552518574080],[719777,31,72066958480646144],[719777,31,36038161461682176],[719777,31,18023762952200192],[719777,31,9016563697459200],[2809803,31,2280388189921316],[4880093,31,540483668],[4924407,31,571751163511316],[5424743,31,79171414075520],[12928461,31,41785896271882]]
E=62
BITS=280
U=1<<BITS


def moment(d,es):
    cs=[1]
    for e in es:
        cs.append(0)
        for i in range(len(cs)-1,0,-1):
            cs[i]+=cs[i-1]<<e
    return sum(c*factorial(d+i-1)//factorial(d-1) for i,c in enumerate(cs))


def normal(m,es):
    cs=[F(1)]
    for e in es:
        cs.append(F())
        for i in range(len(cs)-1,0,-1):
            cs[i]+=cs[i-1]/(1<<e)
    d=1;s=F(1)
    for i in range(1,len(cs)):
        d*=m-i+1
        s+=cs[i]/d
    return s


def decode(target):
    es=[]
    while (delta:=target-moment(1,es)):
        e=(abs(delta)&-abs(delta)).bit_length()-1
        if e>E:break
        es.append(e)
    return es


def verify():
    lower=upper=U
    out=[]
    orders={r[0] for r in rows}
    for j in range(2,rows[-1][0]+1):
        l,u=lower*j,upper*j
        shift=l.bit_length()-1-BITS
        lower=l>>shift;upper=(u+(1<<shift)-1)>>shift
        if j not in orders: continue
        for m,k,mask in rows:
            if j!=m:continue
            base=[i for i in range(1,E+1) if mask>>i&1]
            assert len(base)<11
            # If its last exponent were <=E, the full m-mark ordinary monomial already wins.
            assert m*(m+1)//2 > 11*E+50
            ordinary=decode(moment(3,base))
            a=normal(m,ordinary)
            c=F(factorial(13),1<<(k+1))*normal(13,base)
            lo=F(lower,U)*a
            hi=F(upper,U)*(a+F(4,m*(1<<E)))
            target_hi=c+F(4*factorial(13),(1<<(k+1))*13*(1<<E))
            assert hi<c or lo>target_hi
            margin=max(c-hi,lo-target_hi)
            out.append(dict(ordinary=m,phase=k,exceptional_base=base,ordinary_prefix=ordinary,
                            precision=BITS,prefix_precision=E,separation_units=(margin*U).__floor__()))
    return out


if __name__=='__main__':
    rows=verify()
    print(json.dumps(dict(precision=BITS,cut=E,cases=len(rows),
        smallest_separation_units=min(r['separation_units'] for r in rows),
        all_positive=all(r['separation_units']>0 for r in rows),
        ordinals=sorted(set(r['ordinary'] for r in rows))),sort_keys=True,indent=2))
