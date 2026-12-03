import json
from collections import Counter
from math import isqrt
from pathlib import Path


def primes(limit):
    return [n for n in range(3, limit+1, 2) if all(n % k for k in range(3,isqrt(n)+1,2))]


def prime_obstructions(labels, partitions, p):
    n = len(labels)
    infinity = n - 1
    residues = [x % p for x in labels[:-1]]
    if len(set(residues)) != len(residues):
        return set()
    nonsquare = [0]*p
    sq = {k*k % p for k in range(1,p)}
    for k in range(1,p):
        nonsquare[k] = int(k not in sq)
    # For L(z)=z-t (finite pole), L(infinity)=1.
    # At most one argument of L vanishes modulo p. Its unit sign is left free.
    # For the pole at infinity, L(z)=1 and L(infinity)=0.
    masks = {0, 1 << infinity}
    for t in range(p):
        bits = sum(nonsquare[(x-t) % p] << i for i,x in enumerate(residues))
        masks.add(bits)
        if t in residues:
            masks.add(bits | (1 << residues.index(t)))
    def dsign(i,j):
        if i == infinity:
            return 0
        if j == infinity:
            return nonsquare[-1]
        return nonsquare[(residues[i]-residues[j]) % p]
    excluded=set()
    for idx, (left,right) in partitions.items():
        ra=next(i for i in left if i not in right)
        cb=next(j for j in right if j not in left)
        base=dsign(ra,cb)
        lmask=sum(1<<i for i in left)
        rmask=sum(1<<j for j in right)
        wantl=sum((dsign(i,cb)^base)<<i for i in left)
        wantr=sum((dsign(ra,j)^base)<<j for j in right)
        if not any((bits & lmask) in (wantl,wantl^lmask)
                   and (bits & rmask) in (wantr,wantr^rmask) for bits in masks):
            excluded.add(idx)
    return excluded


def sieve(grid):
    keep=dict(enumerate(grid['passing_partitions']))
    cert={}
    for p in primes(257):
        if not keep: break
        eliminated=prime_obstructions(grid['signed_labels'],keep,p)
        for idx in eliminated: del keep[idx]; cert[idx]=p
    return {'id':grid['id'],'excluded_by_prime':cert,'unexcluded':list(keep)}

if __name__ == '__main__':
    out=[sieve(grid) for grid in json.loads(Path('projective-grids.json').read_text())]
    for prefix in ('near','egense'):
        g=[x for x in out if x['id'].startswith(prefix)]
        print(prefix, 'excluded',sum(len(x['excluded_by_prime']) for x in g),'unexcluded',sum(len(x['unexcluded']) for x in g),'primes',Counter(p for x in g for p in x['excluded_by_prime'].values()))
    Path('projective-local-certificates.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
