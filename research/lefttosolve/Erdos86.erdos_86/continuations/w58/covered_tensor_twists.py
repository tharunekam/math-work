"""Exhaust the square patterns of a family of regular covered Q16 signings."""
from collections import Counter
from itertools import combinations, product


def edge_index(x, i):
    return 8*i + (x & ((1<<i)-1)) + ((x>>(i+1))<<i)


def seed_mask(x):
    return sum(((0xe7dbe77e>>edge_index(x,i))&1)<<i for i in range(4))


SEED = [seed_mask(x) for x in range(16)]
VERTICES = 1<<16
ALL = (1<<VERTICES)-1


def component_labels(i):
    # The root set has one representative per edge of direction i.
    contexts = [x for x in range(16) if not (x & (1<<i))]
    negative = [x for x in contexts if not (SEED[x] & (1<<i))]
    assert len(negative)==2 and (negative[0]^negative[1]).bit_count()==3
    colors = {x:int((x^negative[0]).bit_count()>=2) for x in contexts}
    boundary = 0
    for x in contexts:
        for k in range(4):
            if i==k or x & (1<<k): continue
            y=x^(1<<k)
            if (SEED[x]^SEED[y]) & (1<<i): assert colors[x]==colors[y]
            else:
                assert colors[x]!=colors[y]
                boundary+=1
    assert boundary==6
    return [colors[x & ~(1<<i)] for x in range(16)]


def construct_rows():
    base=[]
    labels=[component_labels(i) for i in range(4)]
    for i in range(4):
        variants={}
        for shift in (0,1,3):
            data=[bytearray(VERTICES//8) for _ in range(4)]
            for x in range(VERTICES):
                outer=sum((((x>>(4*k))&15).bit_count()%2)<<k for k in range(4))
                block=(x>>(4*i))&15
                local=SEED[block^(shift if labels[i][outer] else 0)]
                local ^= 0 if SEED[outer] & (1<<i) else 15
                for j in range(4):
                    if local & (1<<j): data[j][x>>3] |= 1<<(x%8)
            variants[shift]=tuple(int.from_bytes(v,'little') for v in data)
        base.append(variants)
    return base


def check(rows,base_vertices,expected_adjacent):
    # Each bit records an endpoint of a retained edge. Compare endpoint pairs.
    for i,row in enumerate(rows):
        assert not ((row^(row>>(1<<i))) & base_vertices[i])
        assert (row & base_vertices[i]).bit_count()==20480
    degrees=[0]*5
    for row in rows:
        carry=row
        for i in range(5):
            degrees[i],carry=degrees[i]^carry,degrees[i]&carry
        assert carry==0
    assert all(bits==(ALL if (10>>i)&1 else 0) for i,bits in enumerate(degrees))
    adjacent=0
    half_pairs=0
    for i,j in combinations(range(16),2):
        roots=base_vertices[i]&base_vertices[j]
        assert roots.bit_count()==16384
        a,b=rows[i],rows[i]>>(1<<j)
        c,d=rows[j],rows[j]>>(1<<i)
        # If both parallel pairs are constant, the face is full, empty or alternating.
        assert roots & ~((a^b)|(c^d))==0
        count=(roots & (a^b) & (c^d)).bit_count()
        assert count in (0,4096,8192)
        adjacent+=count
        half_pairs+=count==8192
    assert adjacent==expected_adjacent
    return adjacent,half_pairs


def main():
    assert all(s.bit_count()==3 for s in SEED)
    for i,j in combinations(range(4),2):
        for v in range(16):
            if v&((1<<i)|(1<<j)): continue
            assert sum(bool(SEED[x] & (1<<k)) for x,k in
                       [(v,i),(v^(1<<j),i),(v,j),(v^(1<<i),j)])==3
    distances={s:sum((a^SEED[x^s]).bit_count() for x,a in enumerate(SEED))//2 for s in (0,1,3)}
    assert distances=={0:0,1:12,3:16}
    base_vertices=[int.from_bytes(bytes(sum(((x+j)&(1<<i)==0) << j for j in range(8))
                    for x in range(0,VERTICES,8)),'little') for i in range(16)]
    variants=construct_rows()
    counts=Counter()
    invariants=set()
    for shifts in product((0,1,3),repeat=4):
        rows=[row for i,s in enumerate(shifts) for row in variants[i][s]]
        total,pairs=check(rows,base_vertices,12288*sum(distances[s] for s in shifts))
        r,s=shifts.count(1),shifts.count(3)
        active=3*r+4*s
        assert pairs==active*(active-1)//2-3*r-6*s
        counts[total]+=1
        invariants.add((total,pairs))
    assert len(counts)==14 and len(invariants)==15 and sum(counts.values())==81
    print('81 signings, each of degree 10 at all 65536 vertices and with 20480 edges per direction.')
    print('All 1966080 squares per signing have at least one changing parallel pair.')
    print('15 distinct invariants combining the adjacent-two total and half-density axis pairs.')
    print('Adjacent-two faces and multiplicities:')
    for count,v in sorted(counts.items()): print(count,v)


if __name__=='__main__':main()
