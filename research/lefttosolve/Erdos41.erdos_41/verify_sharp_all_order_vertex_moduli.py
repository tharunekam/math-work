"""Check complete ordinary B_h integer labels for the all-order near-alias examples."""

from itertools import combinations_with_replacement


def row(p, h, prescribed):
    e = (h+1)//2
    B = 4*(h+1)**2*p
    c = ((5*h+1)*p)//(10*h)
    top_exp = h if h%2==0 else h+1
    evens = [top_exp]+list(range(2,h,2))
    odds = list(range(3,h,2))+[1]
    assert len(evens)==e and len(evens)+len(odds)==h
    xs = [x for x in range(p) if 100*h*x <= p or 50*h*abs(2*x-(2*c-p)) <= p]
    center = set(x for x in xs if 50*h*abs(2*x-(2*c-p)) <= p)
    M = B**e+prescribed
    def label(x):
        low = (h+1)*p+sum(B**j*pow(x-c,k,p) for j,k in enumerate(evens))
        high = sum(B**j*(x if k==1 else pow(x-c,k,p)) for j,k in enumerate(odds))
        return low+M*high
    for x in center:
        z = 2*c-p-x
        assert z in center and z != x and (label(x)-label(z))%M==0
    sites = [0,1]+[label(x) for x in xs]
    assert sites==sorted(set(sites))
    sums = set()
    for terms in combinations_with_replacement(sites,h):
        n = sum(terms)
        assert n not in sums, terms
        sums.add(n)
    return len(xs),len(center),len(sums)


if __name__=="__main__":
    for h in range(2,10):
        for slack in (0,17):
            print(1009,h,slack,*row(1009,h,slack))
