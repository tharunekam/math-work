"""Exact path-tilt, square death-field and cutoff-moment identities used in the wider tube."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def paths(k,n,g,A):
    out={}
    def visit(i,q,ds,weight):
        horizon=n-i
        rate=horizon+q+A*Q(n*q,i+g)
        if q:
            visit(i,q-1,ds[:-1]+(ds[-1]+1,),weight*q/rate)
        if horizon or q==0:
            weight=weight*horizon/rate if horizon else weight
            if i==k:
                out[ds]=weight
            else:
                visit(i+1,q+1,ds+(0,),weight)
    visit(1,1,(0,),Q(1));return out


def square_death_endpoints(k,A,marks):
    # Independent endpoint expansion under death-stage marks. Endpoint labels
    # are integers i,...,k, with cumulative masses K_i mark_i/(K_k mark_k).
    KK=[Q(i,i+A*k) for i in range(1,k+1)]
    b=[kk*z/(KK[-1]*marks[-1]) for kk,z in zip(KK,marks)]
    value=Q(0)
    for endpoints in product(*(range(i,k) for i in range(k))):
        mass=prod(b[j] if j==i else b[j]-b[j-1] for i,j in enumerate(endpoints))
        for l in range(k-1):
            count=sum(i<=l<j for i,j in enumerate(endpoints))
            nu=k-l-1
            mass*=nu/(nu+count/KK[l])
        value+=mass
    return value*(KK[-1]*marks[-1])**k


def path_shape_ratio(ds, k,n,g,A):
    q=1
    val=Q(1)
    for i,di in enumerate(ds,1):
        def scale(pop):
            if not pop:
                return Q(1)
            b=Q(n*pop,i*(n-i+pop))
            return (1+Q(g,i))/(1+Q(g,i)/(1+A*b))
        for _ in range(di):
            val*=scale(q);q-=1
        if n>i:
            val*=scale(q)
        q+=1
    return val


def main():
    npath=nmark=0
    for k in range(2,8):
        for A in (Q(1,12),Q(1,8)):
            sq=paths(k,k,0,A)
            for marks in ([1+Q(i,25*k) for i in range(k)], [1+Q((i+1)%3,100) for i in range(k)]):
                direct=sum(p*prod(z**d for z,d in zip(marks,ds)) for ds,p in sq.items())
                assert direct==square_death_endpoints(k,A,marks)
                nmark+=1
            for h in (0,1,2):
                n=k+h
                ref=paths(k,n,0,A)
                for g in (1,2):
                    actual=paths(k,n,g,A)
                    for ds,p in ref.items():
                        assert actual[ds]==p*path_shape_ratio(ds,k,n,g,A)
                        npath+=1
    print(f'{nmark} exact saturated death-field endpoint comparisons; {npath} marked path shape ratios')


if __name__=='__main__':
    main()
