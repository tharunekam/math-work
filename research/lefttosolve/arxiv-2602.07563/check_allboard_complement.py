"""Exact checks of the first-hold / cumulative-death complementary transform."""
from fractions import Fraction as Q
from math import factorial,prod,comb
from collections import defaultdict
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json

def physical(k,m,n,u):
    z=Q(m*n,k)*u;prev=[Q(1)]
    for i in range(1,k+1):
        h=n-k+i;row=[]
        for j in range(i):
            rhs=h*prev[j]
            if j:rhs+=(m-j)*((i-j+1)*z*row[j-1]+h*prev[j-1])
            row.append(rhs/((m-j)*h-(i-j)*z))
        row.append(prev[-1]+z*row[-1]/h);prev=row
    return prev[-1]

def dual(k,m,n,t):
    A=[None]+[Q(n*i,k*(n-k+i)) for i in range(1,k+1)]
    B=[None]+[Q(m*(k-d),k*(m-d)) for d in range(1,k)]
    def ratio(a,r):
        assert 0<=a<=r<=1
        return ((1+(1-r)*t)/(1+(1-a)*t),Q(1) if a==1 else (1-r)/(1-a))
    # each key carries actual probability, complementary transform, and its atom
    state={(0,0,False,0):[Q(1)]*3}
    for i in range(1,k+1):
        new=defaultdict(lambda:[Q(0)]*3);nu=m-i
        for (s,M,early,_),(p,v,w) in state.items():
            mask=M
            def send(end,prop,p=p):
                if not prop:return
                losses=s+1-end
                key=(end,mask,early or (i<k and losses>0),losses if i==k else 0)
                for j,y in enumerate((p,v,w)):new[key][j]+=prop*y
            for h in range(s+1,0,-1):
                d=i-h
                if h==s+1:r=A[i]
                else:
                    assert 1<=d<k and not (mask >> d)&1
                    mask|=1<<d;r=B[d]
                a=Q(m*n*h,k*(n-k+i)*(nu+h));g,atom=ratio(a,r);v*=g;w*=atom
                if nu:send(h,Q(nu,nu+h),p)
                death=Q(h,nu+h);p*=death;v*=death;w*=death
            send(0,Q(1),p)
        state=new
    mass=Q(0);val=Q(0);by=[Q(0)]*(k+1);earlymass=Q(0)
    for (_,mask,early,last),(p,v,w) in state.items():
        mass+=p
        for d in range(1,k):
            if not (mask>>d)&1:
                g,at=ratio(Q(0),B[d]);v*=g;w*=at
        val+=v;by[last]+=w
        if early:earlymass+=w
    assert mass==1 and earlymass==0
    target=Q(factorial(k),k**k)
    assert by==[target*comb(k,d)*Q(k,m)**d*(1-Q(k,m))**(k-d) for d in range(k+1)]
    u=t/(1+t)
    assert val==physical(k,m,n,u)*prod((1-r*u for r in A[1:]+B[1:]),start=Q(1))
    return len(state)

def main():
    here=Path(__file__).resolve().parent
    src=next(p for p in [here/'finite-ranks'/'finite_rank.cpp',here.parent/'wastlund-finite-ranks'/'finite_rank.cpp'] if p.exists())
    boards=0;comparisons=0;atoms=0;endpoints=0
    with TemporaryDirectory(dir=here) as tmp:
        exe=Path(tmp)/'finite_rank'
        run(['g++','-O3','-std=c++17',str(src),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        for k in range(2,8):
            for m in sorted({k,k+1,2*k,3*k+1}):
                for n in sorted({k,k+2,2*k+1,4*k}):
                    boards+=1
                    for t in (Q(-1,3),Q(0),Q(1,2),Q(2)):
                        dual(k,m,n,t);comparisons+=1;atoms+=k+1
                    p=list(map(int,run([exe,'--poly',str(k),str(min(m,n)),str(max(m,n))],check=True,text=True,capture_output=True).stdout.split()))
                    interior=prod((1-Q(m*n*(i-d),k*(n-k+i)*(m-d)) for i in range(1,k) for d in range(1,i)),start=Q(1))
                    assert Q(sum(p),p[0])==Q(factorial(k),k**k)*interior
                    endpoints+=1
    print(json.dumps(dict(boards=boards,ranks=[2,3,4,5,6,7],rational_transform_comparisons=comparisons,
        terminal_binomial_atom_entries=atoms,independent_polynomial_endpoint_checks=endpoints,
        scope='exact rational arithmetic and GMP algebra; no Lean verdict',passed=True),indent=2))
if __name__=='__main__':main()
