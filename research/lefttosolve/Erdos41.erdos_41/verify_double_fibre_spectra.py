"""Audit sum-free spectra, exact modulus fibres and repeated-term triple labels."""

from collections import Counter
from itertools import combinations_with_replacement

def prime(n):
    return n >= 2 and all(n%d for d in range(2,int(n**0.5)+1))

def prime_after(n):
    while not prime(n+1):
        n+=1
    return n+1

def b3(row):
    labels=set()
    for triple in combinations_with_replacement(sorted(row),3):
        v=sum(triple)
        assert v not in labels, triple
        labels.add(v)
    return len(labels)

def spectrum(values,L,M,p,B):
    def site(y):
        F=pow(y,4,p)+B*pow(y,2,p)
        top=M*(L+y)
        return (top+4*F+top%2)//2
    row=[site(y) for d in values for y in (-d,d)]
    groups={}
    for x in row:
        groups.setdefault(x%M,[]).append(x)
    assert all(len(g)==2 for g in groups.values())
    assert sorted((max(g)-min(g))//M for g in groups.values())==values
    assert max(row)-min(row)==M*max(values)
    return b3(row)

def triple_fibres():
    T=[1,2,4,5,10,11,13,14]
    assert all(a+b!=2*c for a in T for b in T for c in T if a!=b)
    K=10*max(T)
    tags=[4**i for i in range(len(T))]
    M=3*max(tags)+1
    row=[r+M*x for t,r in zip(T,tags) for x in (0,K+t,4*K+2*t)]
    assert Counter(x%M for x in row)==Counter({r:3 for r in tags})
    return b3(row)

if __name__=='__main__':
    checked=triples=0
    for L in range(1,15):
        p=prime_after(max(3*L,3))
        B=4*p
        bound=3*(4*(B+1)*p+1)
        for mask in range(1,1<<L):
            D=[j+1 for j in range(L) if mask>>j&1]
            if any(a+b in D for a in D for b in D):
                continue
            for M in (bound+1,prime_after(bound)):
                checked+=1
                triples+=spectrum(D,L,M,p,B)
    print('sum-free spectrum rows, exact integer triples:',checked,triples)
    print('three-fibre lower example, exact integer triples:',triple_fibres())
