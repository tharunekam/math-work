from pell_ec import *
from export_points import vectors
import gzip,json,sys

def emit(t,s,radius,bitcap,out):
    a,b,c=1,12*t+7,12*t*t+19*t+8
    C=Curve(a,b,c)
    xs=known(t,s)
    idx=[0,2,3]
    tors=[None,(F(-a*b),F(0)),(F(-a*c),F(0)),(F(-b*c),F(0))]
    ms=[]
    for i in idx:
        P=point(xs[i],a,b,c);m={0:None}
        for k in range(1,radius+1):
            m[k]=C.add(m[k-1],P);m[-k]=C.neg(m[k])
        ms.append(m)
    seen=set();ab={}
    for u,v,w in vectors(radius,3):
        if next((i for i in (u,v,w) if i),1)<0:continue
        if (u,v) not in ab:ab[u,v]=C.add(ms[0][u],ms[1][v])
        P=C.add(ab[u,v],ms[2][w])
        for i,T in enumerate(tors):
            Q=C.add(P,T)
            if Q is None:continue
            x=Q[0]/C.d
            if x.numerator.bit_length()>bitcap or x.denominator.bit_length()>bitcap or x in seen:continue
            seen.add(x);out.write(f"{a}\t{b}\t{c}\t{u},{v},{w}\t{i}\t{x.numerator}\t{x.denominator}\n")
    return len(seen)

if __name__=='__main__':
    counts=[]
    with gzip.open(sys.argv[1],'wt',compresslevel=5) as out:
        out.write('a\tb\tc\tcoefficients_of_P0_P2_P3\ttorsion\tx_numerator\tx_denominator\n')
        for t,s in pell(int(sys.argv[2])):
            count=emit(t,s,int(sys.argv[3]),int(sys.argv[4]),out);counts.append((t,count))
    print(counts)
