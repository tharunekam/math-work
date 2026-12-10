"""Exhaustive alternating self-adjoint root test in symplectic dimensions 0,2,4,6.
All arithmetic uses Python integer bitsets over GF(2); no dependencies.
"""
import json
from itertools import combinations


def eye(n):return tuple(1<<i for i in range(n))
def zero(n):return (0,)*n


def mul(A,B):
    C=[]
    for a in A:
        s=0
        while a:
            l=a&-a;s^=B[l.bit_length()-1];a^=l
        C.append(s)
    return tuple(C)


def add(A,B):return tuple(a^b for a,b in zip(A,B))
def rank(A):
    piv={}
    for a in A:
        while a:
            j=a.bit_length()-1
            if j in piv:a^=piv[j]
            else:piv[j]=a;break
    return len(piv)


def remainder(a,b):
    while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a


def irreducibles(n):
    ans=[]
    for d in range(1,n+1):
        for f in range(1<<d,1<<(d+1)):
            if all(remainder(f,g) for g in ans if 2*(g.bit_length()-1)<=d):ans.append(f)
    return ans


def evaluate(P,f):
    n=len(P);M=zero(n);I=eye(n)
    for j in range(f.bit_length()-1,-1,-1):
        M=mul(M,P)
        if f>>j&1:M=add(M,I)
    return M


def profile(T):
    n=len(T);r=n;M=eye(n);drops=[]
    for _ in range(n+1):
        M=mul(M,T);s=rank(M);drops.append(r-s)
        if s==r:return drops
        r=s
    raise AssertionError('rank did not stabilize')


def permitted(P,polys):
    for f in polys:
        e=f.bit_length()-1;b=profile(evaluate(P,f))
        if any(x%(2*e) for x in b):return False
        if any(x<y or (x==y and x%(4*e)) for x,y in zip(b,b[1:])):return False
    return True


def alternating_operators(n):
    """P=J*M for M symmetric hollow, J standard hyperbolic matrix."""
    edges=list(combinations(range(n),2));h=n//2
    for mask in range(1<<len(edges)):
        M=[0]*n
        for p,(i,j) in enumerate(edges):
            if mask>>p&1:M[i]|=1<<j;M[j]|=1<<i
        yield tuple(M[h:]+M[:h])


def run():
    reports=[]
    for n in (0,2,4,6):
        polys=irreducibles(n);ops=list(alternating_operators(n));root_map={mul(A,A):A for A in ops}
        accepted=0;negative=None;positive=None
        for P in ops:
            ok=permitted(P,polys)
            assert ok==(P in root_map)
            if ok:
                accepted+=1
                if positive is None and P!=zero(n) and P!=eye(n):positive={'operator_rows':P,'root_rows':root_map[P]}
            elif negative is None:
                negative={'operator_rows':P,'obstructions':[{'polynomial_bits':f,'drops':profile(evaluate(P,f))} for f in polys if not permitted(P,[f])]}
        reports.append(dict(dimension=n,irreducibles_tested=len(polys),operators=len(ops),rootable=len(root_map),excluded=len(ops)-accepted,accepted=accepted,positive=positive,negative=negative))
    return dict(all_passed=True,reports=reports,total_operators=sum(r['operators'] for r in reports),total_rootable=sum(r['rootable'] for r in reports),total_excluded=sum(r['excluded'] for r in reports))


if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
