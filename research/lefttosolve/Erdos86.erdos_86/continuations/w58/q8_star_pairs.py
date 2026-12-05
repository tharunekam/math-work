"""Exact gains and neutral first hops for two complete vertex stars in Q8."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip

from q8_two_axis_neutral import FACES, edge


def bits(mask):
    while mask:
        z = mask & -mask
        yield z.bit_length()-1
        mask ^= z


DIM = 8
ALL = (1 << 256)-1
CONTAINS = [sum(1<<m for m in range(256) if m & s == s) for s in range(256)]
DISJOINT = [sum(1<<m for m in range(256) if not m & s) for s in range(256)]
SIZE = [sum(1<<m for m in range(256) if m.bit_count()==s) for s in range(9)]
AT_LEAST = [sum(SIZE[s:]) for s in range(9)]
INC = [[edge(x,i) for i in range(8)] for x in range(256)]
STARS = []
for inc in INC:
    row = [0]*256
    for m in range(1,256):
        b = m & -m
        row[m] = row[m ^ b] | (1 << inc[b.bit_length()-1])
    STARS.append(row)
PAIRS = [((1<<i)|(1<<j),i,j) for i,j in combinations(range(8),2)]


def check_graph(g, sz):
    assert g.bit_count() == sz and all(g & f != f for f in FACES)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path)
    p.add_argument('--new',type=Path)
    args = p.parse_args()
    graphs = [int(w,16) for w in args.input.read_text().split()]
    seeds = set(graphs)
    assert len(seeds)==len(graphs)
    targets = set();stats = Counter();single_outside = 0
    for ix,g in enumerate(graphs):
        check_graph(g,682)
        own = [sum(((g >> e)&1)<<i for i,e in enumerate(row)) for row in INC]
        restricted = [[a for a,i,j in PAIRS if (g >> INC[x ^ (1<<i)][j]) & 1
                       and (g >> INC[x ^ (1<<j)][i]) & 1] for x in range(256)]
        def allowed(x,delta):
            result = ALL
            distance = delta.bit_count()
            for a in restricted[x]:
                if (distance==1 and a&delta) or (distance==2 and a==delta):
                    continue
                result &= ~CONTAINS[a]
            return result
        for x in range(256):
            local = allowed(x,0)
            d = own[x].bit_count()
            if d<8 and local & AT_LEAST[d+1]:
                m = next(bits(local & SIZE[d+1]))
                h = (g & ~STARS[x][255]) | STARS[x][m]
                check_graph(h,683)
                print(f'683-edge single-star witness seed={ix} center={x} mask={h:0256x}')
                return
            for m in bits(local & SIZE[d]):
                h = (g & ~STARS[x][255]) | STARS[x][m]
                single_outside += h not in seeds
        for delta in range(1,256):
            distance = delta.bit_count()
            if distance not in (1,2):
                continue
            for x in range(256):
                y = x ^ delta
                if x>y:
                    continue
                stats[distance,'pairs'] += 1
                ax = allowed(x,delta);ay = allowed(y,delta)
                old = own[x].bit_count()+own[y].bit_count()
                shared = distance == 1
                constraints = 0
                if shared:
                    k = delta.bit_length()-1
                    old -= int(bool(own[x]&delta))
                    constraints = sum(1<<i for i in range(8) if i!=k and
                                      ((g >> INC[x^(1<<i)][k])&1))
                count = 0;fixed = g & ~(STARS[x][255] | STARS[y][255])
                for m in bits(ax & AT_LEAST[max(0,old-8)]):
                    need = old-m.bit_count()
                    allowed_y = ay
                    if shared:
                        if m&delta:
                            need += 1
                            allowed_y &= CONTAINS[delta] & DISJOINT[m&constraints]
                        else:
                            allowed_y &= ~CONTAINS[delta]
                    elif m&delta==delta:
                        allowed_y &= ~CONTAINS[delta]
                    if need>8:
                        continue
                    for n in bits(allowed_y & AT_LEAST[max(0,need)]):
                        count += 1
                        if m==own[x] and n==own[y]:
                            continue
                        h = fixed | STARS[x][m] | STARS[y][n]
                        if h.bit_count()>=683:
                            extra = h.bit_count()-683
                            changing = h & (STARS[x][255]|STARS[y][255])
                            while extra:
                                b = changing&-changing;changing^=b;h^=b;extra-=1
                            check_graph(h,683)
                            print(f'683-edge pair-star witness seed={ix} centers={x},{y} mask={h:0256x}')
                            return
                        assert h.bit_count()==682
                        if h not in targets:
                            check_graph(h,682);targets.add(h)
                        stats[distance,'neutral changes'] += 1
                assert count>=1
                stats[distance,'flexible'] += int(count>1)
    new = sorted(targets-seeds)
    for distance in (1,2):
        print('center distance',distance,'pairs',stats[distance,'pairs'],
              'flexible',stats[distance,'flexible'],'changed assignments',stats[distance,'neutral changes'])
    print('Neutral single-star moves outside input',single_outside)
    print('Distinct changed targets',len(targets),'outside input',len(new))
    print('No 683-edge gain from an interacting pair. Disjoint square neighborhoods add their independent optima.')
    if args.new:
        data = ''.join(f'{h:0256x}\n' for h in new).encode()
        args.new.write_bytes(gzip.compress(data,mtime=0) if args.new.suffix=='.gz' else data)


if __name__ == '__main__':
    main()
