"""Exact all-Pell-index test for marks Mr and Ms, for each specified positive scale M."""
from math import isqrt,prod
from pathlib import Path
from collections import Counter
import argparse,json,hashlib
def times(a,b):
    q=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            q[i+j]+=x*y
    return q
def B(k):
    q=times(times(k,k),[-1,0,1]);v=times(k,[9,6]);q[0]+=1
    for i,x in enumerate(v):q[i]+=x
    return q
def val(a,z):
    y=0
    for i in reversed(a):y=y*z+i
    return y
def cut(m):
    d=16*m
    N=times(times(B([m]),B([8*m])),B([9*m,8*m]))
    Q=[3*(128*m**4-1576*m**3-6015*m*m+20792*m-13377),
       -72*m*(24*m**3-65*m*m+176*m-147),
       -16*m*m*(96*m*m-591*m+188),
       1152*m**3*(m+3),1024*m**4]
    R=[d*d*a-b for a,b in zip(N,times(Q,Q))]
    assert R[4:]==[0]*5
    while R and R[-1]==0:R.pop()
    if not R:return None
    # Q>=Q4*z^4/2 and |R|<Q force strict proximity to the nearest integer when R !=0.
    # The last term accounts separately for every positive root of the residual polynomial.
    bounds=[1,2*sum(map(abs,Q[:-1]))//Q[-1]+1,2*sum(map(abs,R))//Q[-1]+1,1+max([abs(x)//abs(R[-1]) for x in R[:-1]]+[0])]
    return max(bounds)
def params(Z):
    marks=[]
    for branch,(h,t) in enumerate([(3,1),(5,3)]):
        j=0
        while (z:=(t*t-5)//4)<=Z:
            if t>=9:
                r,s=((h-t)//2)**2-1,((h+t)//2)**2-1;c=2*t*t-1
                assert r+s==6*z+9 and r*s==z*z-1 and c==8*z+9
                marks.append((z,c,r,s,branch,j,t))
            h,t=3*h+4*t,2*h+3*t;j+=1
    return sorted(marks)
def square(z):
    return isqrt(z)**2==z
def value(c,x):
    return (1+x)*(1+8*x)*(1+c*x)
def linearB(k,z):return (k*z+3)**2-(k-1)*(k-8)
def run(lo,hi):
    stats=Counter();baselines=[];possible=[];maxZ=0;maxJ=0;maxT=0;mxM=None;digest=hashlib.sha256();rows=[]
    for m in range(lo,hi+1):
        cutoff=cut(m);stats['multipliers']+=1
        if cutoff is None:
            assert m==1
            stats['identicalSquare']+=1
            for z,c,r,s,branch,j,t in params(10**6):
                assert square(value(c,r)) and square(value(c,s))
                baselines.append([m,branch,j,t])
            continue
        if cutoff>maxZ: maxZ=cutoff;mxM=m
        if not rows or rows[-1][0]<=cutoff:
            rows=params(200*cutoff)
        for z,c,r,s,branch,j,t in rows:
            if z>cutoff:break
            stats['PellCases']+=1;maxJ=max(maxJ,j);maxT=max(maxT,t)
            N=linearB(m,z)*linearB(8*m,z)*linearB(c*m,z)
            assert N==value(c,m*r)*value(c,m*s)
            if not square(N):continue
            stats['squareProducts']+=1
            if not (square(value(c,m*r)) and square(value(c,m*s))):continue
            stats['bothSquares']+=1
            X=[1,r,z,s,m*r,m*s]
            hit=dict(M=m,h=isqrt(2*t*t+7),t=t,c=c,X=X,Y=[isqrt(value(c,x)) for x in X],six=len(set(X))==6)
            assert all(y*y==value(c,x) for x,y in zip(X,hit['Y']))
            possible.append(hit)
        digest.update(f'{m} {cutoff}\n'.encode())
    return dict(range=[lo,hi],stats=dict(stats),maxCutoff=maxZ,argmaxM=mxM,maxCheckedPellIndex=maxJ,maxCheckedPellT=maxT,multiplierCutoffDigest=digest.hexdigest(),scaleOneControls=baselines,possible=possible)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('lo',type=int);p.add_argument('hi',type=int);a=p.parse_args()
    print(json.dumps(run(a.lo,a.hi),separators=(',',':')))
