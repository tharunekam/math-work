"""Standard-library exhaustive pair-direction verifier for the specified seven-cube.

All four row independent-set choices are enumerated above a rigorous cardinality cutoff.
The four local edges of each mutable square share a single exterior 5-bit index.
"""
from collections import Counter
from itertools import combinations

N = 7
MASKS = tuple(int(w, 16) for w in (
    'b67bebe17ebeb16b', 'e31dbebb27d7e73d', '9edb7977eb6b7bd6', 'f7f6673cd764edfb',
    'e51b69cdda9627ce', '98f7ebdef93cfb9b', 'b669799669969669'))
LAYERS = [[v for v in range(1 << N) if not v & (1 << d)] for d in range(N)]
EDGES = {(d,v) for d,m in enumerate(MASKS) for t,v in enumerate(LAYERS[d]) if m & (1 << t)}


def retained(d, v):
    return (d, v & ~(1 << d)) in EDGES


def degree(v):
    return sum(retained(d, v) for d in range(N))


def face_census():
    count = Counter()
    for d,f in combinations(range(N), 2):
        for v in set(LAYERS[d]) & set(LAYERS[f]):
            a = retained(d, v) + retained(d, v ^ (1 << f))
            b = retained(f, v) + retained(f, v ^ (1 << d))
            count[tuple(sorted([a,b]))] += 1
    return count


def row_choices(d, f, bit, outside):
    z_vertices = [v | (bit << f) for v in outside]
    p0 = [z for z in range(32) if z.bit_count() % 2 == 0]
    p1 = [z for z in range(32) if z.bit_count() % 2 == 1]
    # Only frozen transverse edges participate in an individual row's conflicts.
    neighbor = []
    for z in p0:
        v = z_vertices[z]
        nr = 0
        for t, w in enumerate(p1):
            delta = v ^ z_vertices[w]
            if delta.bit_count() == 1:
                k = delta.bit_length() - 1
                if retained(k, v) and retained(k, v ^ (1 << d)):
                    nr |= 1 << t
        neighbor.append(nr)
    limit = 1 << len(p0)
    excluded = [0] * limit
    for bits in range(1, limit):
        low = bits & -bits
        excluded[bits] = excluded[bits-low] | neighbor[low.bit_length()-1]
    maximum = max(bits.bit_count() + 16 - excl.bit_count() for bits,excl in enumerate(excluded))
    return maximum, excluded, p0, p1


def embed(mask, positions):
    return sum(1 << positions[t] for t in range(len(positions)) if mask & (1 << t))


def near_maxima(row, slack):
    maximum, excluded, p0, p1 = row
    choices = []
    for bits, forbidden in enumerate(excluded):
        allowed = 65535 ^ forbidden
        total = bits.bit_count() + allowed.bit_count()
        if total < maximum - slack:
            continue
        left = embed(bits, p0)
        positions = [z for t,z in enumerate(p1) if allowed & (1 << t)]
        full = left + sum(1 << z for z in positions)
        for count in range(total - (maximum - slack) + 1):
            for omitted in combinations(positions, count):
                mask = full - sum(1 << z for z in omitted)
                choices.append((maximum - mask.bit_count(), mask))
    return sorted(choices)


def edge_set_for_pair(i, j, masks, outside):
    kept = {(d,v) for d,v in EDGES if d not in (i,j)}
    for (d,f,b),mask in zip([(i,j,0),(i,j,1),(j,i,0),(j,i,1)], masks):
        kept.update((d, v | (b << f)) for z,v in enumerate(outside) if mask & (1 << z))
    return kept


def extrema(i, j):
    outside = sorted(set(LAYERS[i]) & set(LAYERS[j]))
    rows = [row_choices(d,f,b,outside) for d,f in [(i,j),(j,i)] for b in (0,1)]
    old = sum(d == i or d == j for d,v in EDGES)
    slack = sum(row[0] for row in rows) - old
    assert slack >= 0
    choices = [near_maxima(row, slack) for row in rows]
    assert all(cs for cs in choices)
    stats = Counter()
    for da,a in choices[0]:
        for db,b in choices[1]:
            if da+db > slack:
                break
            for dc,c in choices[2]:
                if da+db+dc > slack:
                    break
                for dd,d in choices[3]:
                    loss = da+db+dc+dd
                    if loss > slack:
                        break
                    if a & b & c & d:
                        continue
                    h = edge_set_for_pair(i, j, (a,b,c,d), outside)
                    deg = [0] * (1 << N)
                    for direction,v in h:
                        deg[v] += 1
                        deg[v ^ (1 << direction)] += 1
                    num = sum((2*x - N)**2 for x in deg) - N * (1 << N)
                    assert num % 8 == 0
                    stats[len(h),num//8] += 1
    assert stats
    return slack, [len(cs) for cs in choices], sorted(stats.items())


if __name__ == '__main__':
    c = face_census()
    d0 = c[0,0] - c[0,2]
    print('E',len(EDGES),'directional sizes',[m.bit_count() for m in MASKS], flush=True)
    print('faces',sorted(c.items()), 'D',d0,'degree histogram',sorted(Counter(degree(v) for v in range(1 << N)).items()), flush=True)
    assert not c[2,2] and d0 > 0
    for i,j in combinations(range(N),2):
        slack, sizes, stats = extrema(i,j)
        print((i,j),'slack',slack,'row counts',sizes,'feasible scores',stats,flush=True)
        assert all(e == len(EDGES) and delta >= d0 for (e,delta), count in stats)
        assert stats == [((len(EDGES), d0), 1)], "pair completion is not unique"
