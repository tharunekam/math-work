"""The same two different input squareclasses survive on all W=±1 mod 27 even."""
from math import isqrt
import json
import sys
from pell_fibers import factors, squarefree_choices, records


def dense(W, bound):
    t,rem=divmod(W*W-1,27)
    assert W>1 and W%2==rem==0 and t%4==1
    a,b,c=(t-1)//4,(9*t-1)//4,t
    k=b-a
    kfac=factors(k)
    d_support=factors(abs((c-a)*(c-b)))
    choices=[d for d in squarefree_choices(d_support)
             if all(pow(d,(p-1)//2,p)==1 for p in kfac if p!=2)]
    out={}
    norms=0
    for d in choices:
        for U,V in records(a*b*d,k,kfac,2*a*b*bound+a+b):
            norms+=1
            x,s=divmod(U-a-b,2*a*b)
            if s or not 1<=x<=bound:
                continue
            w,r=divmod(1+c*x,d)
            if r or isqrt(w)**2!=w:
                continue
            f=(1+a*x)*(1+b*x)*(1+c*x)
            y=isqrt(f)
            assert y*y==f
            out[x]=y
    assert out[3]==(3*t+1)*W//4 and out[36*t-12]==(3*t-2)*(6*t-1)*(9*t-2)
    return dict(W=W,abc=[a,c,b],classes=len(choices),norms=norms,
                marks=sorted(out.items()))


if __name__=='__main__':
    low,high,exponent=map(int,sys.argv[1:])
    bound=10**exponent
    for W in range(low,high+1):
        if W%54 in [26,28]:
            print(json.dumps(dense(W,bound)),flush=True)
