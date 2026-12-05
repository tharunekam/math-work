"""Test both local square classes of all branching H2 slope languages."""
from collections import deque
from fractions import Fraction
from math import gcd
from sympy.utilities.iterables import strongly_connected_components
from cycle_structure import decompose
from endpoint_graph import live_graph
from ratio_graph import periodic_ratio


def valuations_allow(number, prime, digits):
    residue = number % (prime ** digits)
    if not residue:
        return True
    v = 0
    while residue % prime == 0:
        residue //= prime
        v += 1
    if v % 2:
        return False
    return residue % min(8, 2 ** (digits-v)) == 1 if prime == 2 else residue % 5 in (1,4)


def certified_unit(number, prime, precision):
    v = 0
    while number % prime == 0:
        number //= prime
        v += 1
    need = 3 if prime == 2 else 1
    unit_square = number % 8 == 1 if prime == 2 else number % 5 in (1,4)
    return v + need <= precision and v % 2 == 0 and unit_square


def path(starts, goal, edges):
    queue = deque(starts)
    previous = {s:None for s in starts}
    while queue:
        s = queue.popleft()
        if s == goal:
            out = [s]
            while previous[out[-1]] is not None:
                out.append(previous[out[-1]])
            return list(reversed(out))
        for t in edges[s]:
            if t not in previous:
                previous[t] = s
                queue.append(t)
    raise AssertionError("unreachable vertex")


def nonzero_predecessors(z, back):
    # Enumerate the first nonzero predecessor before any necessary run of zeroes;
    # revisiting a zero-state contributes only removable common zero padding.
    queue = deque([[z]])
    used = {z}
    while queue:
        hist = queue.popleft()
        for t in back[hist[-1]]:
            if t[0]:
                yield hist+[t]
            elif t not in used:
                used.add(t)
                queue.append(hist+[t])


def witness(r, starts, edges, join, actual_history, cyclic_history):
    real = list(reversed([t for t in actual_history if t is not None]))+[join]
    if None not in actual_history:
        real = path(starts,real[0],edges)[:-1]+real
    assert real[0] in starts
    back = list(reversed(cyclic_history))+[join]
    cycle = path([join],back[0],edges)[:-1]+back
    assert cycle[0]==cycle[-1] and len(cycle)>1
    prefix = ''.join(str(x[0]) for x in real)
    block = ''.join(str(x[0]) for x in cycle[1:])
    assert periodic_ratio(prefix,block)==r
    x = int(prefix)+Fraction(int(block),10**len(block)-1)
    # Multiplying by the square of the denominator preserves local square class.
    for scale in (2,20):
        z = scale*x.numerator*x.denominator
        if all(certified_unit(z,p,z.bit_length()+6) for p in (2,5)):
            return (prefix,block,scale)
    raise AssertionError("incompatible reconstructed periodic witness")


def local_test(r, depth):
    starts, edges = live_graph(r)
    starts = [s for s in starts if s in edges]
    initial = set(starts)
    all_edges = [(u,v) for u,children in edges.items() for v in children]
    components = strongly_connected_components((list(edges),all_edges))
    incoming = {s:[] for s in edges}
    for u,v in all_edges:
        incoming[v].append(u)
    unfinished = False
    largest_depth = 0
    for comp in components:
        if len(comp)==1 and comp[0] not in edges[comp[0]]:continue
        members=set(comp)
        back={s:[t for t in incoming[s] if t in members] for s in comp}
        for join in comp:
            for c in back[join]:
                # All compared histories are in reverse order starting before join.
                pairs=[([a],[c]) for a in incoming[join] if a[0]!=c[0]]
                if join in initial:
                    if c[0]:
                        pairs.append(([None],[c]))
                    else:
                        for h in nonzero_predecessors(c,back):
                            pairs.append(([None]*len(h),h))
                for left,right in pairs:
                    a,c = left[-1],right[-1]
                    value=(a[0] if a is not None else 0)-c[0]
                    stack=[(left,right,value,1)]
                    while stack:
                        left,right,v,k=stack.pop()
                        largest_depth=max(largest_depth,k)
                        viable=[s for s in (2,20) if all(valuations_allow(s*v,p,k) for p in (2,5))]
                        if not viable: continue
                        if any(all(certified_unit(s*v,p,k) for p in (2,5)) for s in viable):
                            return 'local-witness',witness(r,starts,edges,join,left,right),largest_depth
                        if k==depth:
                            unfinished=True
                            continue
                        a,c=left[-1],right[-1]
                        before=[None] if a is None else incoming[a]+([None] if a in initial else [])
                        for ap in before:
                            digit=ap[0] if ap is not None else 0
                            for cp in back[c]:
                                stack.append((left+[ap],right+[cp],v+(digit-cp[0])*10**k,k+1))
    return ('depth-unresolved' if unfinished else 'excluded'),None,largest_depth


if __name__=='__main__':
    import json,sys
    sys.setrecursionlimit(200000)
    outcomes={}
    maximum=0
    for d in range(2,101):
        for n in range(1,d):
            if gcd(n,d)!=1 or 70*n*n>33*d*d:continue
            r=Fraction(n*n,d*d)
            if decompose(r)[0]!='continuum':continue
            kind,out,precision=local_test(r,32)
            maximum=max(maximum,precision)
            outcomes[str(Fraction(n,d))]={'result':kind,'digits':precision,'witness':out}
    from collections import Counter
    print('statuses',Counter(v['result'] for v in outcomes.values()))
    print('maximum explored depth',maximum)
    print('non-excluded increments:',', '.join(k for k,v in outcomes.items() if v['result']!='excluded'))
    with open(sys.argv[1],'w') as f:json.dump(outcomes,f,indent=2);f.write('\n')
