"""Exact checks for residues and genuine zeros on balanced exponential matching boards."""
from fractions import Fraction as Q
from math import comb, factorial, prod


def raw_numerator(k,m,n,z):
    # Common denominator clearing one antidiagonal at a time.
    zn,zd=z.numerator,z.denominator
    inc=[0]*(k+2)
    inc[1]=1
    done=0
    for level in range(1,2*k+1):
        lo=(level+1)//2
        hi=min(k,level)
        factor=[1]*(hi+2)
        suffix=[1]*(hi+2)
        for s in range(hi,lo-1,-1):
            q=2*s-level
            if q:
                factor[s]=(m-level+s)*(n-k+s)*zd-q*zn
            suffix[s]=suffix[s+1]*factor[s]
        new=[0]*(k+2)
        pre=1
        done*=suffix[lo]
        for s in range(lo,hi+1):
            q=2*s-level
            w=inc[s]*pre*suffix[s+1]
            pre*=factor[s]
            if q:
                w*=(n-k+s)*zd
                new[s]+=q*w
                w*=m-s
            if s==k:
                done+=w
            else:
                new[s+1]+=w
        inc=new
    return Q(done,prod((m-d)*(n-k+s)*zd for s in range(1,k+1) for d in range(s)))


def actual(k,m,n,z,at_pole=False):
    R=Q(m*n,k)
    p=Q(factorial(k),k**k)
    u=z/R
    natural=raw_numerator(k,m,n,z)
    den=Q(1)
    for s in range(2,k):
        for d in range(1,s):
            c=R*(s-d)/((m-d)*(n-k+s))
            if at_pole and (s,d)==(k-1,1):
                assert c*u==1
                den*=c/k**2
            else:
                assert 1-c*u>0
                den*=1-c*u
    return natural/(p*den)


def generalized(x,j):
    return prod((x-i)/(i+1) for i in range(j))


def proposed_residue(k,m,n):
    K,L=k-1,k-2
    a,b=m-k,n-k
    z=Q((m-1)*(n-1),L)
    w=1-z/n
    C=Q((a+K)*(b+1),L)
    B=Q((b+K)*(a+1),L)
    flux=Q(0)
    v=Q(1)
    for j in range(K):
        flux+=v*(K-j)*(b+K-j)
        v*=((C-1)*j-B)/(C*(j+1))
    nu=-a/w
    h=Q(m-1,n*(a+1))
    terminal=h**K*(generalized(nu,K)*(B-1)**K+Q(n,K)*sum(generalized(nu,j)*(B-1)**j for j in range(K)))
    if m>=n:
        assert terminal>0
    return Q(k,m)**k*Q(k*k,m*n*L)*(a+k*w)*flux*terminal


def balanced(k,a,d):
    q=k+a
    i=k-d
    z=Q(q*(a+i),i)
    if d==1:
        calc=1-Q(a*(k-1),k*(a+1))
    else:
        assert d==2
        if a==1:
            cubic=k**3-16*k**2+25*k-12
            calc=Q(2*(k+1)*cubic,27*k*(k-2)*(k-1)**2)
        else:
            g=(a**5+3*a**4*k-a**4+3*a**3*k**2-4*a**3+a**2*k**3+3*a**2*k**2-12*a**2*k+8*a**2+2*a*k**3-10*a*k**2+16*a*k-8*a-4*k**3+20*k**2-32*k+16)
            calc=Q(-2*(a+k)*g,k*(a+2)**3*(k-2)*(k-1)*(a+k-2))
    normalized=Q(k,q)**k*Q(a+i,i)**i*calc
    assert normalized==actual(k,q,q,z),(k,q,d,normalized,actual(k,q,q,z))
    assert (normalized>0)==(d==1 or (a==1 and k>=15))
    return normalized


if __name__=='__main__':
    ctr=0
    for k in range(3,20):
        for a,b in [(0,0),(1,0),(1,1),(2,1),(0,7),(7,4),(2*k,3),(2*k+1,1),(k*k,1),(k*k,2),(113,1)]:
            m,n=k+a,k+b
            z=Q((m-1)*(n-1),k-2)
            r=actual(k,m,n,z,True)
            assert r==proposed_residue(k,m,n)==proposed_residue(k,n,m)
            ctr+=1
        for a in [1,2,3,4,k,k*k]:
            for d in (1,2):
                balanced(k,a,d)
    r=proposed_residue(7,120,8)
    assert r==Q(557445387812443438119602769139,951873639642865808179200000000000000)
    print(ctr,'exact finite physical residue formulas and transpositions')
    print(17*6*2,'exact physical boundary values, including sign transition k=14 to k=15')
    print('positive residue at k=7,m=120,n=8:',r)
