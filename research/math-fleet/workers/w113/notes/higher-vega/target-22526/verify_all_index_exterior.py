"""Finite source witnesses for the exact all-index exterior spectrum in the accompanying proof."""
import argparse
import itertools
import json
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path

from verify_full_face_collar import ORIGINAL_SHA, read
from verify_original_circular_domains import find_hom

BASE = Path(__file__).resolve().parent
CHECK_INDICES = (3, 4, 7, 12)
RING = {j: {(j - 1) % 6, (j + 1) % 6, 6 + j % 2} for j in range(6)}
RING[6] = {0, 2, 4, 7}
RING[7] = {1, 3, 5, 6}


def rows(index):
    n = 3 * index - 1
    core = [{(v + a) % n for a in range(index, 2 * index)} for v in range(n)]
    external = [{n + k for k in RING[j]} for j in range(8)]
    for j in range(6):
        phase = j % 3
        for v in range(phase * index, min((phase + 1) * index, n)):
            external[j].add(v)
            core[v].add(n + j)
    return core + external


def ordered_core(index):
    return [phase * index + rank for rank in range(index) for phase in range(3)
            if phase * index + rank < 3 * index - 1]


def topological_order(incoming):
    pending = set(incoming)
    order = []
    while pending:
        v = next((v for v in sorted(pending) if not (incoming[v] & pending)), None)
        if v is None:
            return None
        order.append(v)
        pending.remove(v)
    return order


def barrier(colors):
    incoming = {v: set() for v in [*colors, 8]}
    for v, a in colors.items():
        if v < 6:
            if a == v % 3:
                return None
            if a == (v + 1) % 3:
                incoming[v].add(8)
            else:
                incoming[8].add(v)
        for w in RING[v] & colors.keys():
            if a == colors[w]:
                return None
            if a == (colors[w]+1) % 3:
                incoming[v].add(w)
    return topological_order(incoming)


def orientation(index, exterior, rotation):
    n = 3 * index - 1
    graph = rows(index)
    colors = {v: (v//index + rotation) % 3 for v in range(n)}
    colors.update({n+j: (a+rotation) % 3 for j,a in exterior.items()})
    assert all(colors[v] != colors[w] for v in colors for w in graph[v] & colors.keys())
    incoming = {v: {w for w in graph[v] & colors.keys() if colors[v] == (colors[w]+1)%3}
                for v in colors}
    order = topological_order(incoming)
    assert order is not None
    ranks = {}
    for v in order:
        ranks[v] = max((ranks[w] + (colors[w] == 2) for w in incoming[v]), default=0)
    d = max(1 + r + (colors[v] == 2) for v, r in ranks.items())
    labels = {v: d*colors[v] + ranks[v] for v in colors}
    edges = check_hom(graph, labels, d)
    return d, edges


def check_hom(graph, images, d):
    assert all(0 <= v < 3*d-1 for v in images.values())
    n = 3*d-1
    edges = 0
    for v,z in images.items():
        for w in graph[v] & images.keys():
            if v < w:
                assert d <= (z-images[w]) % n < 2*d
                edges += 1
    return edges


def fixed_extension(i, mask):
    """Exhaust ring labels forced by the identity, then all images for both apices."""
    n = 3*i-1
    graph = rows(i)
    ring = [j for j in range(6) if mask>>j&1]
    choices = [((2*i-1,), (0,), (i-1,i))[j%3] for j in ring]
    for values in itertools.product(*choices):
        sel = dict(zip(ring,values))
        if any(sel[w] not in graph[sel[v]] for v in ring for w in RING[v] & sel.keys()):
            continue
        domains = [{x for x in range(n) if all(x in graph[sel[j]] for j in ring if j%2==b)}
                   if mask>>(6+b)&1 else {None} for b in (0,1)]
        if any(x is None or y is None or y in graph[x] for x in domains[0] for y in domains[1]):
            return True
    return False


def colorings(mask):
    sites = [j for j in range(8) if mask >> j & 1]
    for values in itertools.product(range(3), repeat=len(sites)):
        col = dict(zip(sites,values))
        if all(col[v] != v % 3 for v in sites if v < 6) and all(
                col[v] != col[w] for v in sites for w in RING[v] & col.keys()):
            yield col


def seed_label(i, v):
    phase, offset = divmod(v, 3)
    return phase*i + (0, 1, i-1)[offset]


def subset(m, domains):
    return any(m & d == m for d in domains)


def run(original):
    old = read(original, ORIGINAL_SHA)['source_rows']
    assert [sum(1<<w for w in r) for r in rows(3)] == old
    for i in CHECK_INDICES:
        seq = ordered_core(i)
        G = rows(i)
        n = 3*i-1
        assert sorted(seq) == list(range(n))
        assert all((w in G[v]) == (w//i == (v//i+1)%3)
                   for a,v in enumerate(seq) for w in seq[a+1:])
        assert all((y in rows(3)[x]) == (seed_label(i,y) in G[seed_label(i,x)])
                   for x in range(8) for y in range(8))
    lit = json.loads((BASE/'original-circular-domains-replay.json').read_bytes())
    levels = json.loads((BASE/'original-circular-four-levels.json').read_bytes())
    ordinary = json.loads((BASE/'original-three-colour-complement.json').read_bytes())
    minima = json.loads((BASE/'original-circular-domains.json').read_bytes())['minimal_obstructions']
    maximal = [255 ^ (1<<j | 1<<((j+1)%6)) for j in range(6)]
    maximal += [255 ^ (1<<j | 1<<(7-j%2)) for j in range(6)]
    maximal.sort()
    checks = Counter()
    schedules = {}
    for m in maximal:
        solutions = []
        for col in colorings(m):
            b = barrier(col)
            if b is not None:
                for rotation in range(3):
                    d, _ = orientation(3, col, rotation)
                    solutions.append((d, list(col.values()), rotation, b))
        d, values, rotation, b = min(solutions)
        assert d <= 4
        col = dict(zip([j for j in range(8) if m>>j&1],values))
        sim = {}
        for i in CHECK_INDICES:
            e, count = orientation(i,col,rotation)
            assert e <= d+i-3
            sim[i] = e
            checks['barrier_edges'] += count
        schedules[m] = dict(colors=col, core_block_topological_order=b, rotation=rotation,
                            attained_indices=sim)
    categories = Counter()
    maps = {}
    sixteen_cases = {}
    for e in range(256):
        domain = (e<<8) | 255
        same = subset(domain, map(int, levels['3']['maximal_witnesses']))
        below3 = subset(domain, lit['maximal_domains'])
        ordinary3 = below3 or subset(domain,map(int,ordinary['new_maximal_maps']))
        assert below3 == subset(e,maximal)
        direct = find_hom(old,domain,3)
        assert (direct is not None) == same
        for i in CHECK_INDICES:
            assert fixed_extension(i,e) == same
            checks['full_identity_extension_problems'] += 1
        natural = next(colorings(e),None)
        assert (natural is not None) == ordinary3
        if same:
            # Compose with the inverse of the core endomorphism so its restriction is the identity.
            reverse = {direct[x]: x for x in range(8)}
            assert len(reverse)==8
            ring = {j: reverse[direct[8+j]] for j in range(8) if e>>j&1}
            for j,v in ring.items():
                if j<6:
                    assert v in ((5,), (0,), (2,3))[j%3]
            maps[e] = ring
            for i in CHECK_INDICES:
                n = 3*i-1
                phi = {v:v for v in range(n)}
                phi.update({n+j: seed_label(i,v) for j,v in ring.items()})
                checks['identity_extension_edges'] += check_hom(rows(i),phi,i)
            kind = 'A_i'
        elif below3:
            kind = 'A_(i+1)'
        elif ordinary3:
            kind = '3'
            assert any((m & domain) == m for m in minima)
        else:
            kind = '4'
            assert any((m & domain) == m for m in ordinary['minimal_exclusions'])
        categories[kind]+=1
        sixteen_cases[e]=kind
    assert list(categories[x] for x in ('A_i','A_(i+1)','3','4')) == [153,68,32,3]
    assert [e for e,k in sixteen_cases.items() if k=='4']==[127,191,255]
    ext4=[1,0,1,2,0,3,2,1]
    for j,c in enumerate(ext4):
        assert (j>=6 or c!=j%3) and all(c!=ext4[w] for w in RING[j])
    # The interval-rank and boundary-compression claims are checked for every edge in each sample index.
    for i in CHECK_INDICES:
        n=3*i-1; core=rows(i)
        for a,v in enumerate((0,i,2*i)):
            domain = set(range(v,min(v+i,n)))
            assert [w for w in range(n) if domain<=core[w]] == [[2*i-1],[0],[i-1,i]][a]
        for x in range(2*i,n):
            assert {w for w in (0,i-1,i,2*i-1) if w in core[x]} == {i-1,i}
        for p in range(3):
            for q in range(3):
                longest = lambda j: max(k for k,v in enumerate(ordered_core(j)) if v//j==q)-min(
                    k for k,v in enumerate(ordered_core(j)) if v//j==p)+1
                assert longest(i)-longest(3)==3*(i-3)
    for i in range(3,101):
        ratio=Fraction(1)
        for d in range(3,i+2):
            beta=Fraction(3*(d-2),5)
            c=beta*(4-beta/(3*d-1))/200
            assert c>Fraction(57*(d-2),5000)
            assert c/(c+Fraction(1,4))>=Fraction(d-2,d+20)
            ratio*=Fraction(d-2,d+20)
        assert ratio==Fraction(1,comb(i+21,22))
    return dict(original_sha256=ORIGINAL_SHA, indices_for_literal_edge_replay=CHECK_INDICES,
                exact_exterior_categories=dict(categories), maximal_below_three_masks=maximal,
                below_three_retaining_both_apices=sum(subset(e,maximal) and (e&192)==192 for e in range(256)),
                ranks_on_twelve_maximal_exteriors=schedules, direct_fixed_core_A3_exterior_maps=maps,
                classification_by_mask=sixteen_cases, edges=checks, checked_collar_product_through_index=100,
                input_sha256={f:sha256((BASE/f).read_bytes()).hexdigest() for f in (
                    'original-circular-domains.json','original-circular-domains-replay.json',
                    'original-circular-four-levels.json','original-three-colour-complement.json')})

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--original',type=Path,default=BASE.parent/'vega16-support-certificates.json')
    print(json.dumps(run(parser.parse_args().original),indent=2))
