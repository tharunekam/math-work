from fractions import Fraction as Q
from math import isqrt,prod
from pathlib import Path
import json
D=Path(__file__).parent

def translated_pool(k,extra,radius=8):
    a,b,c=map(Q,(1,k+4,(k+3)**2));S=a+b+c;B=a*b+a*c+b*c;C=a*b*c;roots=[-1/a,-1/b,-1/c]
    def add(U,V):
        if U is None:return V
        if V is None:return U
        x,y=U;u,v=V
        if x==u:
            if y==-v:return None
            m=(3*C*x*x+2*B*x+S)/(2*y)
        else:m=(v-y)/(u-x)
        z=(m*m-B)/C-x-u
        return(z,m*(x-z)-y)
    def both(U):
        return [U,(U[0],-U[1])] if U else [None]
    def seq(P):
        vals=[None]
        for i in range(radius):vals.append(add(vals[-1],P))
        return vals
    found={}
    P=(Q(0),Q(1));x=Q(extra);y=Q(isqrt(int((1+a*x)*(1+b*x)*(1+c*x))));assert y*y==(1+a*x)*(1+b*x)*(1+c*x)
    for i,L in enumerate(seq(P)):
        for j,R0 in enumerate(seq((x,y))):
            for sg,R in enumerate(both(R0)):
                U=add(L,R)
                for tors,r in enumerate([None]+roots):
                    T=U if r is None else add(U,(r,0))
                    if T and T[0]>0 and T[0].denominator==1:
                        X,Y=T;assert Y.denominator==1 and Y*Y==(1+a*X)*(1+b*X)*(1+c*X)
                        found[int(X)]=[i,-j if sg else j,tors]
    return sorted(found)

res=[]
for line in (D/'first-arm-extra.tsv').read_text().splitlines():
    k,*extras=map(int,line.split())
    hits=set()
    for x in extras:hits.update(translated_pool(k,x))
    print(k,sorted(hits),flush=True)
    res.append({'k':k,'extra':extras,'hits':sorted(hits)})
(D/'first-arm-group.json').write_text(json.dumps(res,indent=2)+'\n')
