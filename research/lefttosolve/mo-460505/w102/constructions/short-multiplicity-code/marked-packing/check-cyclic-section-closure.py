"""Recover bounded-rank span certificates for the 32-point abstract extremal packing."""
from itertools import combinations


def subset_mask(xs):
    return sum(1 << x for x in xs)


def points(mask):
    return [i for i in range(32) if (mask >> i) & 1]


base = ((0,2,5,9),(0,1,12,18),(0,8,16,24))
blocks = sorted({subset_mask((x+s)%32 for x in b) for s in range(32) for b in base})
containing = [[b for b in blocks if (b>>x)&1] for x in range(32)]


def closure(seed):
    out = list(seed)
    known = subset_mask(seed)
    used = []
    for x in out:
        for b in containing[x]:
            fresh = b & ~known
            if fresh and fresh & (fresh-1)==0:
                y = fresh.bit_length()-1
                used.append((points(b^fresh),y))
                known |= fresh
                out.append(y)
    return out, used


if __name__ == '__main__':
    import json
    for size, threshold in ((4,14),(5,18),(6,26)):
        best = 0
        for tail in combinations(range(1,32),size-1):
            seed = (0,*tail)
            out, proof = closure(seed)
            best = max(best,len(out))
            if len(out)>=threshold:
                print(json.dumps(dict(seed=seed,span=out,steps=proof)))
                break
        else:
            print('exhausted',size,'maximum',best)
