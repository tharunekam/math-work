"""Audit the published Table 1 lower-bound coloring against this target."""
from collections import Counter
from encode import make_clauses
from itertools import product
import json
from pathlib import Path

source = 'https://math.colgate.edu/~integers/k32/k32.pdf'
cells = ''.join("""
22221222 22212222 21222122 22222222
12222221 22222122 22222211 22222222
22121222 22212222 22212122 22222212
22222222 22212122 22222222 22222212
22222222 11221122 22222221 22222222
22222222 12122222 22222221 22222222
12122222 22122222 21212222 22222211
22222222 12222212 22222122 22222222
12221222 22122222 212222
""".split())
assert len(cells) == 278
p = tuple(s == '1' for s in cells)
clauses = list(make_clauses())
def failures(bits):
    return [(k,c) for k,c in clauses if not any(bits[abs(l)-1] == (l>0) for l in c)]
def steps(bits):
    return [d for d in range(1,140) if bits[278-d] and bits[278-2*d]]
assert all(k=='negated_endpoint' for k,c in failures(p))
assert 16 <= sum(p) <= 140
comp = []
for dir,p1 in [('original',p),('reversed',p[::-1])]:
    # Align the end of a red-terminated historical substring to the new red endpoint.
    for stop in range(277,-1,-1):
        if p1[stop] and not p1[stop-1] and not p1[stop-2]:
            missing = 278-stop
            if missing > 6: break
            residual = [(k,c) for k,c in clauses if not any(
                p1[abs(l)-1-missing] == (l>0) for l in c if abs(l)>missing)]
            for head in product([False,True],repeat=missing):
                full = head+p1[:stop]
                unsat = [(k,c) for k,c in residual if not any(full[abs(l)-1]==(l>0) for l in c)]
                assert all((len(c)>0 and (any(abs(lit)<=missing for lit in c))) for k,c in unsat)
                comp.append({'dir':dir,'end':stop,'missing':missing,'length_valid_suffix':stop+1,
                    'head':[int(x) for x in head],'red_count':sum(full),
                    'violations':len(unsat),'examples':[[k,c] for k,c in unsat[:30]]})
res={'source':source,'red_cells_zero_based':[i for i,x in enumerate(p) if x],
     'red_count':sum(p),'endpoint_steps':steps(p),'reversed_steps':steps(p[::-1]),
     'suffix_example':min(comp,key=lambda c:(-c['length_valid_suffix'],c['violations']))}
Path('witness.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res,indent=1))
