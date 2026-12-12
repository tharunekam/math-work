"""Independent Fraction replay of the exact two-private-prime sharp examples."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,lcm
import json

def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def scale(a,v): return a[0]*v,a[1]*v
def norm(a): return a[0]**2+a[1]**2
def power(a,n):
    if n==0:return (1,0)
    z=power(a,n//2); z=mul(z,z)
    return mul(z,a) if n%2 else z

def quotient(a,b): return scale(mul(a,(b[0],-b[1])),F(1,norm(b)))
def denom(a): return lcm(a[0].denominator,a[1].denominator)
def distance(a,b): return norm(sub(a,b))

def main():
    reps=[(2,1),(3,2),(4,1),(5,2),(6,1),(5,4)]
    data=[]; edges=0; checks=0
    for pi,lam in zip(reps,reps[1:]):
        p,l=norm(pi),norm(lam)
        for e,f in [(3,1),(4,1),(5,2)]:
            q=(p*l)**e; r=p**f; s=l**f
            a1=mul(power(pi,e-2*f),power(lam,e-2*f)); G=mul(power(pi,e),power(lam,e))
            C=l**(2*e)*pow(l**(2*e),-1,p**(2*e))
            t=add(power(G,2),scale(a1,q*C))
            z=quotient(t,mul(power(pi,2*e-2*f),power(lam,2*e)))
            z2=quotient(sub(t,scale(a1,q)),mul(power(pi,2*e),power(lam,2*e-2*f)))
            assert denom(z)==denom(z2)==1
            A=[(0,0),a1,(0,1)]; B=[scale(t,F(1,q)),scale(z,F(1,r)),add(a1,scale(z2,F(1,s)))]
            assert len(set(A))==len(set(B))==3 and set(A).isdisjoint(B)
            assert [denom(b) for b in B]==[q,r,s]
            mat=[[distance(a,b) for b in B] for a in A]
            assert mat[0][0]==mat[0][1] and mat[1][0]==mat[1][2]
            D=q//gcd(q,lcm(r,s)**2)
            assert D==norm(a1)
            labels={d for row in mat for d in row}; edges+=9
            assert len(labels)==7 and all(d.denominator!=1 for d in labels)
            eligible=[[(i,[denom(B[k]) for k in range(3) if k!=j and row[k]==row[j] and denom(B[k])!=denom(B[j])]) for i,row in enumerate(mat)] for j in range(3)]
            for j,entries in enumerate(eligible):
                for (i,rs),(k,ss) in combinations(entries,2):
                    for rr in rs:
                        for tt in ss:
                            v=denom(B[j]); d=v//gcd(v,lcm(rr,tt)**2)
                            assert norm(sub(A[i],A[k]))%d==0; checks+=1
            data.append(dict(p=str(p),l=str(l),e=e,f=f,q=str(q),r=str(r),s=str(s),D=str(D),K=len(labels),labels=[str(mat[0][0]),str(mat[1][0])]))
    print(json.dumps(dict(edges=edges,checks=checks,cases=data),indent=2))

if __name__=='__main__':main()
