"""Exactly test a finite subgroup box on each of the selected Pell specializations."""
from fractions import Fraction
from itertools import product
import gzip,json,sys
from math import prod,isqrt

def solve(row,R):
    abc,marks,params=row
    _,b,c=abc;A=b*c;B=b+c+A;C=1+b+c
    def add(p,q):
        if p is None:return q
        if q is None:return p
        x,y=p;u,v=q
        if x==u and y==-v:return None
        m=(3*A*x*x+2*B*x+C)/(2*y) if x==u else (v-y)/(u-x)
        w=(m*m-B)/A-x-u
        return w,-y+m*(x-w)
    def mult(p):
        a={0:None}
        for n in range(1,R+1):
            a[n]=add(a[n-1],p);a[-n]=(a[n][0],-a[n][1])
        return a
    s,t=params['s'],params['t']
    xr=9*t+4
    w=(1+xr)*(1+2*xr)*(3+xr)//3
    xl=14*t+9+4*s
    yl=-2*(198*s*t*t+283*s*t+101*s+612*t**3+1310*t*t+939*t+225)
    generators=[(Fraction(x),Fraction(y)) for x,y in ((0,1),(xr,w),(xl,yl))]
    assert all(y*y==prod(1+k*x for k in abc) for x,y in generators)
    muls=[mult(p) for p in generators]
    found={x:y for x,y in marks}
    count=0
    for i,j in product(range(0,R+1),range(-R,R+1)):
        p=add(muls[0][i],muls[1][j])
        for k in range(-R,R+1):
            if (i,j,k)<(0,0,0):continue
            q=add(p,muls[2][k]);count+=4
            if q is None:continue
            x=q[0]
            xs={x}
            for a0,b0,c0 in ((1,b,c),(b,1,c),(c,1,b)):
                d=a0*x+1
                if d:
                    xs.add((Fraction((a0-b0)*(a0-c0),A)/d)-Fraction(1,a0))
            for z in xs:
                if z<=0 or z.denominator!=1:continue
                X=z.numerator;Y2=prod(1+a*X for a in abc);Y=isqrt(Y2)
                assert Y*Y==Y2
                found[X]=Y
                if len(found)>=6:print('SIX',abc,sorted(found.items()),flush=True)
    return {'t':t,'s':s,'abc':abc,'coefficient_bound':R,'cases':count,'marks':sorted(found.items())}

if __name__=='__main__':
    source,bound,out=sys.argv[1:]
    with open(source) as f,gzip.open(out,'wt') as dst:
        for line in f:
            z=solve(json.loads(line),int(bound))
            print(json.dumps(z,separators=(',',':')),file=dst,flush=True)
            print(z['t'],len(z['marks']),flush=True)
