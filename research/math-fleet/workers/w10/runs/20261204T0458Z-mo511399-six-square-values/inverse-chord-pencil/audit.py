"""Replay integer sign bands by Descartes transforms; avoid real-root isolation."""
import json
from math import comb,prod,isqrt
from pathlib import Path
from fractions import Fraction as Q
D=Path(__file__).resolve().parent

def shift(f,a):
    return [sum(c*comb(j,i)*a**(j-i) for j,c in enumerate(f) if j>=i) for i in range(len(f))]
def evalp(f,t):
    v=0
    for c in reversed(f):v=t*v+c
    return v
def integer_bands(nn,dd):
    # G=(N−6D)D in ascending powers. Then C≥6 iff G≥0 and D≠0.
    n,d=list(reversed(nn)),list(reversed(dd))
    a=[(n[i] if i<len(n) else 0)-6*d[i] for i in range(len(d))]
    f=[sum(a[i]*d[k-i] for i in range(len(a)) if 0<=k-i<len(d))for k in range(len(a)+len(d)-1)]
    limit=1
    while not all(x<0 for x in shift(f,limit)):
        limit*=2
    accepted=[];nodes=0
    def walk(a,b):
        nonlocal nodes
        nodes+=1
        if a>b:return
        if a==b:
            if evalp(f,a)>=0 and evalp(d,a)!=0:accepted.append([a,b])
            return
        g=shift(f,a);deg=len(f)-1
        v=[sum(g[i]*(b-a)**i*comb(deg-i,k-i)for i in range(k+1))for k in range(deg+1)]
        if max(v)<0:return
        if min(v)>0:
            accepted.append([a,b]);return
        c=(a+b)//2;walk(a,c);walk(c+1,b)
    walk(1,limit)
    bands=[]
    for a,b in accepted:
        if bands and a==bands[-1][1]+1:bands[-1][1]=b
        else:bands.append([a,b])
    vals=[i for a,b in bands for i in range(a,b+1) if evalp(n,i)%evalp(d,i)==0]
    return bands,vals,dict(tail_from=limit,recursive_intervals=nodes)
def main():
    inp=json.loads((D/'deformations.json').read_text())
    rows=[];tot=0
    for row in inp['cases']:
        b,v,s=integer_bands(row['N'],row['D'])
        assert b==row['positive_integer_C_ge6_bands'] and v==[z['t']for z in row['integer_C']]
        tot+=sum(j-i+1 for i,j in b)
        rows.append(dict(fixed=row['fixed_leftover'],pairs=row['pairs'],independent_integer_C=v,**s))
    # Actual ordinates on the three lines, using an exact derivative at R.
    h=Q(779,46);k=Q(406725,46);A,B,C=332,15511,15180
    lam=(A+2*B*h+3*C*h**2)/C
    slopes=[]
    for t,u in [(8,89),(4,17),(17,4870844)]:
        d=C*(lam-(t-h)*(u-h))/(2*k)
        ys=[]
        for x in [t,u,h]:
            y=k+d*(x-h)
            assert y*y==1+A*x+B*x*x+C*x**3==prod(1+a*x for a in (1,55,276))
            ys.append(str(y))
        slopes.append(dict(pair=[t,u],slope=str(d),ordinates=ys))
    assert tot==357789 and sum(len(r['independent_integer_C'])for r in rows)==2
    (D/'audit.json').write_text(json.dumps(dict(total=tot,cases=rows,verified_lines=slopes),indent=2)+'\n')
    print(tot,slopes)
if __name__=='__main__':main()
