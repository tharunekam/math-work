from itertools import combinations_with_replacement, permutations


def check(S, b, k, order):
    prev = {(): frozenset(tuple((x // b**i) % b for i in order) for x in S)}
    width = 0
    for j in range(k):
        width += len(set(prev.values()))
        nxt = {pre+(v,):frozenset(digs[1:] for digs in suff if digs[0]==v)
               for pre,suff in prev.items() for v in range(b)}
        # Prefixes with same suffix language are precisely the states in a minimal layer.
        seen = set()
        for values in nxt.values():
            assert not (len(values)>1 and values in seen)
            seen.add(values)
        prev = nxt
    assert len(S) <= len(set(prev.values())) + b*width


if __name__=='__main__':
    verified = 0
    for b,k in [(2,3),(2,4),(3,2)]:
        extent=b**k
        for mask in range(1<<extent):
            S=tuple(i for i in range(extent) if mask>>i&1)
            sums=list(map(sum,combinations_with_replacement(S,2)))
            if len(sums)!=len(set(sums)):
                continue
            for order in permutations(range(k)):
                check(S,b,k,order)
                verified += 1
    print(f'{verified} exhaustive Sidon-set/digit-order combinations passed')
