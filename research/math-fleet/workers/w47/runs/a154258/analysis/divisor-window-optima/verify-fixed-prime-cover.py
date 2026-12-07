"""Exact covering radius for the fixed fourteen odd primes below 53."""
import json
from pathlib import Path

PRIMES = (3,5,7,11,13,17,19,23,29,31,37,41,43,47)


def shifts(parity, count):
    fib = [1,2]
    while fib[-1] <= 150_000:
        fib.append(sum(fib[-2:]))
    eligible = {a + b*b for a in fib for b in fib if a%2 or b%2}
    return sorted(h for h in eligible if h%2 != parity)[:count]


def covered(points):
    groups = []
    for p in PRIMES:
        masks = {}
        for i,h in enumerate(points):
            masks[h%p] = masks.get(h%p,0) | (1 << i)
        choices = [(r,mask) for r,mask in sorted(masks.items()) if mask.bit_count()>1]
        groups.append((p,choices))
    groups.sort(key=lambda g:(-max((v.bit_count() for _,v in g[1]),default=0),g[0]))
    seen = set()
    witness = []

    def search(mask, first, slots):
        left = mask.bit_count()
        if left <= slots:
            unused = (p for p in PRIMES if not any(q==p for q,_ in witness))
            for index,h in enumerate(points):
                if mask >> index & 1:
                    p = next(unused)
                    witness.append((p,h%p))
            return True
        if not slots or first==len(groups):
            return False
        state = (mask,first,slots)
        if state in seen:
            return False
        seen.add(state)
        gains = []
        for _, choices in groups[first:]:
            gain = max(((m & mask).bit_count() for _,m in choices),default=0)-1
            if gain>0:
                gains.append(gain)
        if slots + sum(sorted(gains,reverse=True)[:slots]) < left:
            return False
        p, choices = groups[first]
        for r, option in choices:
            next_mask = mask & ~option
            if next_mask.bit_count()+1 >= left:
                continue
            witness.append((p,r))
            if search(next_mask,first+1,slots-1):
                return True
            witness.pop()
        return search(mask,first+1,slots)

    yes = search((1<<len(points))-1,0,len(PRIMES))
    if yes:
        assert all(p in PRIMES for p,_ in witness)
        assert len(set(p for p,_ in witness))==len(witness)
        assert all(any(h%p==r for p,r in witness) for h in points)
    return {'covered':yes,'states':len(seen),'classes':witness}


if __name__=='__main__':
    data=[]
    for parity,left in ((0,104),(1,120)):
        for n in (left,left+1):
            xs=shifts(parity,n)
            result=covered(xs)
            assert result['covered'] == (n==left)
            data.append({'inputParity':parity,'points':n,'lastShift':xs[-1],**result})
    print(json.dumps(data,indent=2))
