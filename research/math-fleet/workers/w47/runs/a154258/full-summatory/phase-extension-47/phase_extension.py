from math import gcd,lcm,prod,log,sqrt
import json
import numpy as np
P=5040
primes=[2,3,5,7,11,13,17,19,23,29,31,41,61,71,83,107,167,181,211,241,281,421,503,541,631,911,1009,1427]
rows=[(6713851068828240920881273333084760680632352381656286,5754472,True),(11252218505098347075991242494972302722571358664786001,5847464,True),(7041775984821203887119110061582504165672395904184010,1281446,False),(10186574146487985209696389133565584833460637614272745,1398028,False)]
Q=prod(primes); phi=prod(p-1 for p in primes)
def fib_period(p):
    a,b=0,1; out=[]
    while True:
        out.append(a); a,b=b,(a+b)%p
        if (a,b)==(0,1): return np.array(out,dtype=np.int64)
def isprime(n): return n>1 and all(n%d for d in range(2,int(sqrt(n))+1))
def old_mask(r):
    s=np.arange(P); mask=(s[:,None]%3!=0)|(s[None,:]%3!=0)
    for p in primes:
        v=fib_period(p); assert P%len(v)==0
        f=np.resize(v,P); g=f*f%p
        mask &= ((f[:,None]+g[None,:])%p!=r%p)
    return mask

def scan(mask,p):
    f=fib_period(p); T=len(f); d=gcd(P,T); L=lcm(P,T)
    # Count old allowed pairs by residue mod d, then count the compatible new lifts.
    C=mask.reshape(P//d,d,P//d,d).sum(axis=(0,2),dtype=np.int64)
    A=np.zeros((d,p),dtype=np.int64); B=A.copy()
    for i,v in enumerate(f): A[i%d,v]+=1; B[i%d,v*v%p]+=1
    D=A.T@C@B
    hist=np.zeros(p,dtype=np.int64); np.add.at(hist,(np.arange(p)[:,None]+np.arange(p)[None,:]).ravel()%p,D.ravel())
    assert int(hist.sum())==int(mask.sum())*(L//P)**2
    return L,hist

def main():
    result=[]
    for r,expected,large in rows:
        mask=old_mask(r); assert int(mask.sum())==expected
        candidates=[]
        for p in range(3,200):
            if p in primes or not isprime(p): continue
            L,hist=scan(mask,p)
            k=int(hist.argmin() if large else hist.argmax()); n=int(hist.sum()-hist[k]); newr=r+Q*((k-r)*pow(Q,-1,p)%p)
            assert newr%Q==r and newr%p==k
            # Compare exact rational coefficients before multiplying by log(phi_golden)^-2.
            num=Q*p*n; den=2*phi*(p-1)*L**2; g=gcd(num,den)
            candidates.append(dict(p=p,period=L,residue_mod_p=k,residue=str(newr),surviving=n,numerator=str(num//g),denominator=str(den//g),coefficient=num/den/log((1+sqrt(5))/2)**2,histogram=hist.tolist()))
        from fractions import Fraction
        best=(max if large else min)(candidates,key=lambda x:Fraction(int(x['numerator']),int(x['denominator'])))
        result.append(dict(old_residue=str(r),old_count=expected,high=large,old_coefficient=Q*expected/(2*phi*P**2)/log((1+sqrt(5))/2)**2,best=best,scanned=len(candidates)))
    print(json.dumps(result,indent=2))
if __name__=='__main__': main()
