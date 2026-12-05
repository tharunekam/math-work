"""Runge completion for a conjugate affine pair of new Pell marks."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import gcd,isqrt,lcm
from pathlib import Path
import argparse,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'paired-inputs'))
from multiplier import params, square, times, val, value

def plus(*polys):
    res=[0]*max(map(len,polys))
    for P in polys:
        for j,c in enumerate(P):res[j]+=c
    return res
def coeff(m,l,b):
    shift=[b,l]
    T=plus([9*m,6*m],times([2],shift))
    V=plus([-m*m,0,m*m],times([9*m,6*m],shift),times(shift,shift))
    N=[1]
    for k in [[1],[8],[9,8]]:
        N=times(N,plus([1],times(k,T),times(times(k,k),V)))
    assert len(N)==9 and N[-1]>0 and square(N[-1])
    # Unique rational polynomial Q/D agreeing with sqrt(N) from z^4 down to z^0.
    cur=[Q(0)]*5;cur[4]=Q(isqrt(N[8]))
    for i in range(3,-1,-1):
        cur[i]=(N[i+4]-times(cur,cur)[i+4])/(2*cur[4])
    d=lcm(*(v.denominator for v in cur));g=[int(v*d) for v in cur]
    R=[d*d*x-y for x,y in zip(N,times(g,g))]
    assert R[4:]==[0]*5
    while R and R[-1]==0:R.pop()
    if not R:return N,d,g,R,None
    cap=max(1,2*sum(map(abs,g[:4]))//g[-1]+1,2*sum(map(abs,R))//g[-1]+1,1+max([abs(x)//abs(R[-1]) for x in R[:-1]]+[0]))
    return N,d,g,R,cap

def model(z,c,r,s,branch,j,t,m,l,b):
    x=m*r+l*z+b;y=m*s+l*z+b
    if min(x,y)<=0:return None
    xx=[1,r,z,s,x,y]
    F=value(c,x);G=value(c,y)
    return xx,F,G

def run(roster,cap_b,deep):
    stats=Counter();mxl=Counter();anysix=[];single=[];pencils=[];cs=sha256();params_cache=[];maxP=[];larg=0;maxJ=0;maxT=0;examples=0;ids=[]
    for m,l in roster:
        if not square(m*m+6*m*l+l*l):raise ValueError((m,l))
        for b in range(-cap_b,cap_b+1):
            N,d,g,R,top=coeff(m,l,b)
            cs.update(f'{m} {l} {b} {top}\n'.encode());stats['sections']+=1
            if top is None:
                stats['squarePolynomials']+=1
                ids.append([m,l,b]);pencils.append(dict(m=m,l=l,b=b,numerator=g,denominator=d))
                # Nonconstant identity cases need a separate explicit finite numerical control.
                zs=params(deep)
            else:
                if top>larg:larg=top;maxP=[m,l,b]
                if not params_cache or params_cache[-1][0]<=top:params_cache=params(200*top)
                zs=params_cache
            for z,c,r,s,branch,j,t in zs:
                if top is not None and z>top:break
                stats['pellTests']+=1;maxJ=max(maxJ,j);maxT=max(maxT,t)
                v=model(z,c,r,s,branch,j,t,m,l,b)
                if v is None:continue
                marks,F,G=v;stats['positivePairs']+=1
                if len(set(marks))<6:stats['collisions']+=1
                if not val(N,z)==F*G:raise ArithmeticError((m,l,b,z))
                left,right=square(F),square(G)
                if left or right:
                    additional=sorted({x for i,x in enumerate(marks[4:]) if [left,right][i]}-set(marks[:4]))
                    if additional:
                        stats['atLeastOneAdditional']+=1
                        if len(single)<32:single.append(dict(m=m,l=l,b=b,t=t,extra=additional))
                if square(F*G):
                    stats['squareProducts']+=1
                    if left and right:
                        stats['twoSquares']+=1
                        if len(set(marks))==6:
                            ys=[isqrt(value(c,h)) for h in marks]
                            assert all(y*y==value(c,h) for h,y in zip(marks,ys))
                            anysix.append(dict(m=m,l=l,b=b,t=t,A=[1,8,c],X=marks,Y=ys))
    return dict(roster=roster,symmetricShiftCap=cap_b,identityControlZ=deep,stats=dict(stats),maxPellIndex=maxJ,maxPellT=maxT,maxCutoff=larg,cutoffAt=maxP,cutoffDigest=cs.hexdigest(),polynomialSquares=pencils,additionalExamples=single,six=anysix)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('b',type=int);p.add_argument('pairs',nargs='+',help='M,L');p.add_argument('--control-z',type=int,default=10**28);a=p.parse_args()
    print(json.dumps(run([tuple(map(int,i.split(','))) for i in a.pairs],a.b,a.control_z),separators=(',',':')))
