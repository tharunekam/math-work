"""Search finite Mordell–Weil boxes on all split-cubic models."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import product
import gzip,json,sys
from math import isqrt,prod

def group(job):
    row,R=job
    abc,marks,meta=row;_,b,c=abc;A=b*c;B=b+c+A;C=1+b+c
    t=meta['v']-1
    pts=[(Fraction(x),Fraction(y)) for x,y in marks if x!=t]
    seeds=[(Fraction(0),Fraction(1)),*pts[:2]]
    def add(p,q):
        if p is None:return q
        if q is None:return p
        x,y=p;u,v=q
        if x==u and y==-v:return None
        h=(3*A*x*x+2*B*x+C)/(2*y) if x==u else (v-y)/(u-x)
        z=(h*h-B)/A-x-u
        return z,-y+h*(x-z)
    def mult(p):
        vals={0:None}
        for j in range(1,R+1):
            vals[j]=add(vals[j-1],p);vals[-j]=(vals[j][0],-vals[j][1])
        return vals
    muls=[mult(p) for p in seeds]
    found=dict(marks);extra=[];scanned=0
    for i,j in product(range(R+1),range(-R,R+1)):
        P=add(muls[0][i],muls[1][j])
        for k in range(-R,R+1):
            if (i,j,k)<(0,0,0):continue
            scanned+=4
            Q=add(P,muls[2][k])
            if Q is None:continue
            x=Q[0];N=x.numerator;D=x.denominator
            for index,(aa,bb,cc) in enumerate(((0,0,0),(1,b,c),(b,1,c),(c,1,b))):
                if not index:z=N;den=D
                else:
                    h=aa*N+D
                    if not h:continue
                    z=(aa-bb)*(aa-cc)*D-bb*cc*h;den=A*h
                if den<0:z,den=-z,-den
                if z<=0 or z%den:continue
                u=z//den
                if u in found:continue
                y2=(1+u)*(1+b*u)*(1+c*u);y=isqrt(y2);assert y*y==y2
                found[u]=y;extra.append([u,y,i,j,k,index])
    if len(found)>=5:print('FIVE+',abc,sorted(found),flush=True)
    return {'abc':abc,'v':meta['v'],'cases':scanned,'extra':extra}

if __name__=='__main__':
    src,R,dest=sys.argv[1:]
    total=Counter();cases=0
    with open(src) as f,gzip.open(dest,'wt') as out,ProcessPoolExecutor(2) as pool:
        for z in pool.map(group,((json.loads(l),int(R)) for l in f),chunksize=5):
            print(json.dumps(z,separators=(',',':')),file=out)
            total[len(z['extra'])]+=1;cases+=z['cases']
    print(json.dumps({'cases':cases,'extra_per_model':total}))
