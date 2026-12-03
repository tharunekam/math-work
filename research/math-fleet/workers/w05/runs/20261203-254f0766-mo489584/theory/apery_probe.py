"""Exploratory finite coin-system screen, not a proof checker.

For finite denominations F with maximum M, find the minimum representable
deficit in each residue modulo M.  Dijkstra edge labels are M-a for a<M.
Store a factorization vector; detect a second distinct vector at the same
minimum distance (permutations do not count separately).
"""
import heapq
import random


def apery_collision(coins):
    coins = tuple(sorted(set(coins)))
    M = coins[-1]
    ds = tuple(M - a for a in coins[:-1])
    dist = [float('inf')] * M
    rep = [None] * M
    alternative = [None] * M
    dist[0] = 0
    rep[0] = (0,) * len(ds)
    heap = [(0, 0)]
    while heap:
        val, r = heapq.heappop(heap)
        if val != dist[r]:
            continue
        if alternative[r] is not None:
            return val, rep[r], alternative[r]
        for i, d in enumerate(ds):
            nr = (r + d) % M
            nv = val + d
            v = list(rep[r])
            v[i] += 1
            v = tuple(v)
            if nv < dist[nr]:
                dist[nr] = nv
                rep[nr] = v
                alternative[nr] = None
                heapq.heappush(heap, (nv, nr))
            elif nv == dist[nr] and v != rep[nr]:
                alternative[nr] = v
    return None


def dissociated(coins):
    sums = {0}
    for a in coins:
        new = {x + a for x in sums}
        if sums & new:
            return False
        sums |= new
    return True


if __name__ == '__main__':
    random.seed(489584)
    checked = 0
    for _ in range(20000):
        small = random.sample(range(2, 300), random.randrange(2, 7))
        a = random.sample(small, random.randrange(2, len(small) + 1))
        M = 1 + sum(a)
        coins = sorted({1, *small, M})
        if dissociated(coins):
            continue
        checked += 1
        result = apery_collision(coins)
        if result is None:
            print('NO APERY COLLISION', coins, flush=True)
            break
    else:
        print('All had minimum-deficit collisions:', checked, flush=True)
