"""Independent integer controls for MovingOrderBand.md."""
from fractions import Fraction
from math import factorial
from json import dumps

def odd(x):
    return x // (x & -x)

def v(x):
    return (x & -x).bit_length()-1

def fall(n,k):
    return factorial(n)//factorial(n-k)

def necessary(k,j,x,small):
    if small:
        return Fraction(fall(x,j-k),2**k) < Fraction(2**v(factorial(j+2)),2**v(factorial(k)))
    return Fraction(fall(x,k-j),2**j) < Fraction(4*2**v(factorial(k)),2**v(factorial(j+2)))

def replay():
    small_orders=[]
    # Accumulate factorial odd parts from scratch, rather than multiplying a short interval.
    units=[1]
    for i in range(1,2049):
        units.append(odd(factorial(i)))
    for A in range(4,11):
        K=2**A
        kept=[[],[]]
        for Q in range(K+2,2*K,2):
            if (units[Q-1] - units[K-1]) % (2*(Q&-Q)):
                continue
            for small in (True,False):
                if small and A%2==0:
                    continue
                k,j=(K-1,Q-3) if small else (Q-1,K-3)
                x=max(1000,j+4 if small else k+2)
                if necessary(k,j,x,small):
                    kept[int(not small)].append(Q-K)
        small_orders.append(dict(K=K,smallerOrdinary=kept[0],smallerExceptional=kept[1]))
    gap_rows=[]
    for g in range(2,20,2):
        cutoff=max(4,(g-1).bit_length()-1+v(g)+1)
        modulus=2*(g&-g)
        rr=[]
        for A in range(4,cutoff+1):
            K=2**A
            if g<K:
                rr.append([A,(units[K+g-1]*pow(units[K-1],-1,modulus))%modulus])
        stable=odd(factorial(g-1))%modulus
        assert rr[-1][1]==stable
        gap_rows.append(dict(g=g,cutoff=cutoff,residues=rr,stable=stable))
    octave=[]
    for k in range(15,64):
        for j in range(13,64):
            K,Q=sorted((k+1,j+3))
            if K&(K-1) or Q<2*K: continue
            p,q=max(k,j),min(k,j)
            low=Fraction(factorial(p),fall(2*p,q))
            upper=Fraction(4*2**v(factorial(k)),2**v(factorial(j+2))) if k>=j else Fraction(2**v(factorial(j+2)),2**v(factorial(k)))
            assert low>=upper
            octave.append(low/upper)
    assert len(octave)==72
    # Check the quotient by direct products and prove the special gap is impossible with N>=M+2 in each sample.
    sampled=0
    for A in range(4,9):
        K=2**A
        for gap in range(2,13):
            for small in (True,False):
                k,j=(K-1,K+gap-3) if small else (K+gap-1,K-3)
                for c in (2,11,34):
                    for b in (2,10,33):
                        M,N=k+c,j+b+2
                        if small and c<=2*b+5:
                            assert Fraction(fall(N,j),fall(M,k))>=Fraction(fall(N,j-k),2**k)
                            sampled+=1
                        if not small and b+2<=2*c+1:
                            assert Fraction(fall(M,k),fall(N,j))>=Fraction(fall(M,k-j),2**j)
                            sampled+=1
        for N in range(K+4,2*K):
            assert Fraction(fall(N,K),fall(N-2,K-1))==Fraction(N*(N-1),N-K)>2*K
    return dict(smallOrders=small_orders,smallGapControls=gap_rows,
      octaveSmallCrossCheck=dict(pairs=len(octave),minimumFactor=str(min(octave))),sampledFullQuotients=sampled)
if __name__=='__main__': print(dumps(replay(),separators=(',',':')))
