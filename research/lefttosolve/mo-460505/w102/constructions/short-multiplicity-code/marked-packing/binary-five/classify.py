"""Unlabelled binary partial two-spreads on five-dimensional binary space."""
from itertools import combinations
from collections import defaultdict
from pathlib import Path
import json

here=Path(__file__).resolve().parent
HOLES={4,5,6,7}
allowed=set(range(1,32))-HOLES
LINES=sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(allowed,2) if (a^b) in allowed})
line_id={l:i for i,l in enumerate(LINES)}
by_point={p:[] for p in allowed}
for i,l in enumerate(LINES):
    for x in l:by_point[x].append(i)
def exact(pending,chosen):
    if not pending:
        yield tuple(sorted(chosen));return
    p=min(pending)
    for i in by_point[p]:
        l=LINES[i]
        if all(x in pending for x in l):yield from exact(pending.difference(l),(*chosen,i))
def induced_line_permutations():
    for e1 in [1,2,3]:
        for e2 in [1,2,3]:
            if e2==e1:continue
            for e4 in sorted(HOLES):
                for e8 in range(8,32):
                    for e16 in range(8,32):
                        if e8>>3==e16>>3:continue
                        basis=[e1,e2,e4,e8,e16]
                        v=[0]
                        for t in basis:v += [u^t for u in v]
                        assert len(set(v))==32
                        yield [line_id[tuple(sorted(v[x] for x in l))] for l in LINES]
def main():
    sols=set(exact(allowed,()))
    perms=list(induced_line_permutations())
    assert len(perms)==len({tuple(s) for s in perms})==9216
    print('lines',len(LINES),'labelled with fixed holes',len(sols),'group',len(perms),flush=True)
    total=len(sols);classes=[]
    while sols:
        r=min(sols)
        orb={tuple(sorted(p[i] for i in r)) for p in perms}
        assert orb<=sols;sols-=orb
        rep={'id':len(classes),'binary_lines':[LINES[i] for i in r],'fixed_hole_orbit_size':len(orb),
             'stabilizer_order':len(perms)//len(orb)}
        classes.append(rep)
        print(rep,flush=True)
    out={'group':'F2^5, addition is bitwise exclusive-or. labels 0..31',
         'holes':sorted(HOLES),'eligible_subspaces':len(LINES),'number_hole_sets':1085,
         'stabilizer_order':len(perms),'labelled_fixed_holes':total,'labelled_total':total*1085,'GL_classes':classes}
    (here/'binary-partial-spreads.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
