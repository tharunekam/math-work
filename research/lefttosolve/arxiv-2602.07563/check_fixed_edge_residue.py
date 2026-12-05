"""Exact finite-pole residues of the physical corner sum, and limiting residue bounds."""
from fractions import Fraction as Q
from math import factorial


def pole_residue(k, a, b):
    m,n=k+a,k+b
    pole=Q(k*k*(m*b+n*a+k),m*n*(k-2))
    z=Q((m-1)*(n-1),k-2)
    def L(s,d):
        return m-d-z*(s-d)/(n-k+s)
    h=Q(0)
    for s in range(1,k-1):
        h=(L(s,0)*h+Q(s,k)*L(k,0))/L(s,1)
    assert L(k-1,1)==0
    derivative=Q(m*n*(k-2),k**3*(n-1))
    residue=(L(k-1,0)*h+Q(k-1,k)*L(k,0))/derivative
    w=1-z/n
    tails=[Q(1)]
    term=Q(1)
    for j in range(1,k+1):
        term*=Q(a+(j-1)*w,j)
        tails.append(tails[-1]+term)
    result=Q(0)
    for d in range(1,k):
        if d>1:
            residue*=Q(k-d,k-d+1)*L(k,d-1)/L(k-1,d)
        result+=residue*tails[k-d]
    return pole,Q(k,m)**k*result


def limit_factor_interval(c,p,steps=180):
    # Direct propagation of the limiting residue up the final column.
    s=term=Q(1)
    for j in range(1,steps+1):
        term*=Q(c*j-p,(c+1)*j)
        s+=term
    ratio=Q(c,c+1) if c else Q(p,steps+1)
    assert ratio<1 and steps>p
    error=abs(term)*ratio/(1-ratio)
    low,high=s-error,s+error
    if c:
        rhs=Q(1+c)**(c-p)
        assert low>0 and low**c<=rhs<=high**c
    else:
        # A second exponential enclosure by alternating Taylor polynomials.
        def poly(n):
            return sum((Q((-p)**j,factorial(j)) for j in range(n+1)),Q(0))
        assert low<=poly(steps+3)<=poly(steps+2)<=high
    return low,high


if __name__=="__main__":
    count=0
    for a in range(9):
        for b in range(9):
            p=1+a+b
            alo,ahi=limit_factor_interval(a,p)
            blo,bhi=limit_factor_interval(b,p)
            assert 0<alo*blo<=ahi*bhi
            for k in range(3,25):
                pole,res=pole_residue(k,a,b)
                t_res=pole_residue(k,b,a)
                assert (pole,res)==t_res and res<0
                if a==b==0:
                    assert res==-pole*Q(k-1,k-2)*Q(k-2,k)**(k-2)
                count+=1
    print(f"{count} exact finite physical residues, negative and transpose-symmetric")
    print("81 limiting product pairs enclosed with exact rational tails; 22 square residues equal the independent exact expression")
