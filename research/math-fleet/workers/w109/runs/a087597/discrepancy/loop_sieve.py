"""Resolve single-cycle candidate H2 endpoints using exact congruence obstructions."""
from collections import Counter, deque
from fractions import Fraction
from math import gcd, isqrt, lcm
from endpoint_graph import live_graph
from cycle_structure import decompose


def eventual_value(prefix, block):
    return int(prefix)+Fraction(int(block),10**len(block)-1)


def simple_cycles(edges):
    # The caller already established each SCC is a simple cycle.
    # In directed DFS every back edge recovers its whole cycle.
    active, finished, successor = {}, set(), {}
    def visit(s, stack):
        if s in finished:
            return
        if s in active:
            cycle=stack[active[s]:]
            for a,b in zip(cycle,cycle[1:]+[s]):
                successor[a]=b
            return
        active[s]=len(stack); stack.append(s)
        for t in edges[s]:
            visit(t,stack)
        stack.pop(); del active[s]; finished.add(s)
    for s in edges:
        if s not in finished:
            visit(s,[])
    return successor


def single_loop_families(r):
    initials, edges=live_graph(r)
    cyc=simple_cycles(edges)
    def walk(s,prefix,variable):
        if s not in cyc:
            for c in edges[s]:
                yield from walk(c,prefix+str(c[0]),variable)
            return
        cycle=[s]; t=cyc[s]
        while t!=s:
            cycle.append(t); t=cyc[t]
        block=''.join(str(v[0]) for v in cycle[1:]+[s])
        if variable is None:
            yield ('fixed', eventual_value(prefix,block))
        else:
            p,v=variable
            # prefix is a fixed word emitted after the variable loop.
            post=eventual_value(prefix,block)/10**len(prefix)
            repeat=Fraction(int(v),10**len(v)-1)
            yield ('moving', int(p)+repeat, post-repeat, len(v))
        for i,t in enumerate(cycle):
            for child in edges[t]:
                if child==cyc[t]:
                    continue
                assert variable is None
                between=''.join(str(z[0]) for z in cycle[1:i+1])+str(child[0])
                yield from walk(child,between,(prefix,block))
    for s in initials:
        if s in edges:
            yield from walk(s,str(s[0]),None)


def square(z):
    return z >= 0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator


def primes_upto(limit):
    return [p for p in range(3,limit+1,2) if all(p%d for d in range(3,isqrt(p)+1,2)) and p!=5]


def sieve_moving(A,B,width,scale,period=2520,prime_bound=1000):
    den=lcm(A.denominator,B.denominator)
    c=int(scale*den**2*A); d=int(scale*den**2*B)
    assert c>0 and d
    # Z(k)=c*q^(2k)+d*q^k is an integer differing from scale*x_k by a rational square.
    residual=set(range(period))
    for p in primes_upto(prime_bound):
        q=pow(10,width,p)
        if pow(q,period,p)!=1:
            continue
        C,D=c,d
        odd=False
        while C%p==0 and D%p==0:
            C//=p;D//=p;odd=not odd
        QR={x*x%p for x in range((p+1)//2)}
        f=1; good=[]
        while True:
            z=(C*f*f+D*f)%p
            good.append(z==0 if odd else z in QR)
            f=(f*q)%p
            if f==1:
                break
        if all(good):
            continue
        residual={k for k in residual if good[k%len(good)]}
        if not residual:
            return True
    return False


def scan(cap):
    counts=Counter()
    unresolved=[]
    all_families={}
    for d in range(2,cap+1):
        for n in range(1,d):
            if gcd(n,d)!=1 or 70*n*n>33*d*d:
                continue
            r=Fraction(n*n,d*d)
            if decompose(r)!=('simple-cycle-rays',1):
                continue
            terms=set(single_loop_families(r))
            fixed=[t[1] for t in terms if t[0]=='fixed']
            moving=[t[1:] for t in terms if t[0]=='moving']
            assert moving
            hits=[(t,s) for t in fixed for s in (2,20) if square(s*t)]
            remain=[]
            for A,B,w in moving:
                for s in (2,20):
                    if not sieve_moving(A,B,w,s):
                        remain.append((A,B,w,s))
            counts['slopes']+=1;counts['fixed']+=len(fixed);counts['moving']+=len(moving)
            counts['fixed-pass']+=len(hits)
            counts['moving-scale-pairs']+=2*len(moving)
            counts['moving-scale-pairs-unresolved']+=len(remain)
            if hits or remain:
                unresolved.append((str(Fraction(n,d)),len(hits),len(remain)))
                all_families[str(Fraction(n,d))]=(hits,remain)
    return counts,unresolved,all_families


if __name__=='__main__':
    import sys
    sys.setrecursionlimit(200000)
    counts,u,_=scan(int(sys.argv[1]))
    print(dict(sorted(counts.items())))
    print('remaining (increment ratio, fixed hits, unresolved variable/scale pairs):',u)
