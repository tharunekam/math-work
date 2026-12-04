"""Verify low caps against the original period-eight packet, without the search code."""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import json

PACKET = ((5,9),(10,4),(17,-3),(22,-8),(8,2),(-1,11),(-4,14),(-13,23))
JUMPS = {a % 8:b-a for a,b in PACKET}
UPPER = tuple(permutations(range(6)))
ROOT = Path(__file__).parent


def verify(t, row):
    encoded = row.split()
    phase, denom, source = map(int, encoded[:3])
    assert phase == t
    arcs = [tuple(map(int,pair.split(','))) for pair in encoded[3:]]
    assert len(dict(arcs)) == len(arcs) == len({y for _,y in arcs})
    assert all(x > 0 and y > 0 and x != y and denom % (x*x-y*y) == 0 for x,y in arcs)
    assert sum((Fraction(1, x*x-y*y) for x,y in arcs), Fraction()) == 0
    # Source and target progressions of frozen arcs are bijections by residue.
    first_out = {(a+t)%8:a+t for a,_ in PACKET}
    first_in = {(b+t)%8:b+t for _,b in PACKET}
    assert len(first_out) == len(first_in) == 8
    free_out = {v for r,v0 in first_out.items() for v in range(v0-8,0,-8)}
    free_in = {v for r,v0 in first_in.items() for v in range(v0-8,0,-8)}
    assert free_out == {x for x,_ in arcs} and free_in == {y for _,y in arcs} | {source}
    assert source not in {y for _,y in arcs}
    cap = dict(arcs)
    def walk(v):
        seen = set()
        while True:
            # Positive strands have jumps +36,+12. From any r=3 anchor above
            # all cap arcs the path therefore ascends forever, with period 48.
            if v > max(free_out) and (v-t)%8 == 3:
                return (v-t-3)%48//8
            assert v > 0 and v not in seen
            seen.add(v)
            if v in cap:
                v = cap[v]
            else:
                assert v >= first_out[v%8]
                v += JUMPS[(v-t)%8]
    # Frozen cycles cannot occur: the three residue tours displace -24,-16,+48.
    # Every finite cycle would therefore contain an added edge; check all their tails.
    for v in cap:
        walk(v)
    starts = (source,t+96,t+104,t+112,t+97,t+105)
    wiring = tuple(map(walk, starts))
    assert sorted(wiring) == list(range(6))
    return {'t':t,'source':source,'arcs':arcs,'denominator':denom,'wiring':wiring}


def traverses_all(wiring, upper):
    seen = set()
    v = 0
    while v not in seen:
        seen.add(v)
        v = upper[wiring[v]]
    return len(seen) == 6


def main():
    for midpoint in {x+y for x,y in PACKET}:
        assert not sum((Fraction(1,x-y) for x,y in PACKET if x+y==midpoint),Fraction())
    result = {}
    for t in range(14,22):
        sample = verify(t,(ROOT/f'trial-{t}.txt').read_text())
        caps = [verify(t,row) for row in (ROOT/f'menu-{t}.txt').read_text().splitlines()]
        cov = [{i for i, hi in enumerate(UPPER) if traverses_all(w['wiring'], hi)} for w in caps]
        uncovered = set(range(len(UPPER)))
        kept = []
        while uncovered:
            best = max(range(len(caps)), key=lambda i:len(cov[i]&uncovered))
            assert cov[best]&uncovered, (t, len(uncovered))
            kept.append(caps[best])
            uncovered -= cov[best]
        for hi in UPPER:
            assert any(traverses_all(c['wiring'],hi) for c in kept)
        result[t] = {'sample':sample,'menu':kept,'high_wirings_covered':len(UPPER),'verified_candidates':len(caps)}
    (ROOT/'certificates.json').write_text(json.dumps(result,indent=1)+'\n')
    print({t:(r['verified_candidates'],len(r['menu']),r['high_wirings_covered']) for t,r in result.items()})

if __name__=='__main__': main()
