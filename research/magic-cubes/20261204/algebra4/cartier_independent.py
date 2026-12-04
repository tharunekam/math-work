"""Rebuild the genus-1348 cover in the variable s=u^3 and certify the unit eigenvalue at 19."""
import numpy as np
from sympy.polys.domains import GF
from sympy.polys.fields import field

p=19

def model():
    K,s=field('s',GF(p))
    upper,lower=s,K.one
    lowers=[lower]
    for j in range(4):
        den=(upper+lower)**3
        upper,lower=lower*(2*upper-lower)**3/den,upper*(2*lower-upper)**3/den
        if j in (1,3):
            lowers.append(lower)
    l1,l4,l16=lowers
    v=(l16-l1)/(l16-l4)
    D=v*(1-v)
    f=D.numer.ring.one
    constant=D.numer.LC/D.denom.LC
    facts=[]
    for poly,sign in ((D.numer,1),(D.denom,-1)):
        _,pieces=poly.sqf_list()
        facts.append([(g.degree(),m) for g,m in pieces])
        for g,m in pieces:
            f*=g**((sign*m)%3)
    f*=constant
    assert f.degree()==450 and f.gcd(f.diff(0)).degree()==0 and f[(0,)]
    ca=np.array([int(c) for c in reversed(f.to_dense())],dtype=np.int64)
    print('degrees of D(s) numerator and denominator',D.numer.degree(),D.denom.degree())
    print('squarefree component (degree,multiplicity) values',facts)
    print('constant and leading coefficients mod 19',ca[0],ca[-1])
    return ca

def nullbasis(M):
    """Full reduction, followed by explicit column vectors for the right kernel."""
    R=M.copy()%p
    n,m=R.shape
    piv=[]
    for j in range(m):
        i=len(piv)
        if i==n:break
        higher=np.flatnonzero(R[i:,j])
        if not len(higher):continue
        k=i+int(higher[0]);R[[i,k]]=R[[k,i]]
        row=(R[i,:]*pow(int(R[i,j]),-1,p))%p
        R=(R-R[:,j,None]*row)%p
        R[i,:]=row;piv.append(j)
    free=sorted(set(range(m))-set(piv))
    Z=np.zeros((m,len(free)),dtype=np.int64)
    Z[free,:]=np.eye(len(free),dtype=np.int64)
    if free:Z[piv,:]=-R[:len(piv),free]%p
    assert not (M@Z%p).any()
    return Z

def main():
    f=model()
    pts=lambda c:sum(x**3%p==c for x in range(p))
    value=lambda s:sum(int(c)*pow(s,i,p) for i,c in enumerate(f))%p
    nh=pts(int(f[-1]))+sum(pts(value(u**3%p)) for u in range(p))
    ne=1+sum((y*y-x*x*x-16)%p==0 for x in range(p) for y in range(p))
    print('point counts (cover, elliptic)',nh,ne)
    a=(p+1-ne)%p; assert a==12
    tr=0;total=0
    for k in (1,2):
        poly=np.array([1],dtype=np.int64)
        for j in range(6*k):poly=np.convolve(poly,f)%p
        for e in range(3):
            inds=np.arange(e,450*k-1,3)
            n=len(inds)
            # Transposed Cartier convention: rows label input monomials.
            powers=(p*(inds[None,:]+1)-1-inds[:,None])//3
            valid=(powers>=0)&(powers<len(poly))
            W=np.zeros((n,n),dtype=np.int64)
            W[valid]=poly[powers[valid]]
            tr+=int(W.trace())
            M=W-a*np.eye(n,dtype=np.int64)
            R=nullbasis(M);L=nullbasis(M.T)
            B=(L.T@R)%p
            assert not nullbasis(B).shape[1]  # No length-2 generalized eigentower
            total+=R.shape[1]
            print('k,residue,dimension,right/left nullity,pairing',k,e,n,R.shape[1],L.shape[1],B.tolist())
    print('total algebraic multiplicity',total,'Cartier trace',tr%p)
    assert tr%p==(p+1-nh)%p and total==3

if __name__=='__main__':main()
