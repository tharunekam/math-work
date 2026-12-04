"""Fully direct replay of a joint star/direction normal-form witness.

No flow solver, MILP, star-link test, or search routines are imported.
For stars, rebuild every replacement and check all coordinate faces.
For directions, enumerate every subset on one site parity side and
directly test possible opposite sites with actual transverse edges;
at n<=5 also exhaust all site subsets as a second independent check.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import sys
import time

ROOT = Path(__file__).resolve().parent


def verify_file(path):
    raw = json.loads(path.read_text())
    n = raw['summary']['n']
    N = 1 << n
    edges = {tuple(sorted(e)) for e in raw['edges']}
    assert len(edges) == len(raw['edges'])
    ambient = [(v, v^(1<<i)) for v in range(N) for i in range(n) if not (v >> i) & 1]
    idx = {e: j for j, e in enumerate(ambient)}
    assert edges <= set(ambient)
    original = sum(1 << idx[e] for e in edges)
    faces = []
    for i, j in combinations(range(n), 2):
        for v in range(N):
            if v & ((1 << i) | (1 << j)):
                continue
            a, b, c, d = v, v^(1<<i), v^(1<<j), v^(1<<i)^(1<<j)
            f = [idx[tuple(sorted(e))] for e in [(a,b), (a,c), (b,d), (c,d)]]
            faces.append((i, j, f, sum(1 << k for k in f)))
    def free(mask):
        return all(mask & fmask != fmask for _, _, _, fmask in faces)
    def degrees(mask):
        ds = [0]*N
        for k, (a,b) in enumerate(ambient):
            if (mask >> k) & 1:
                ds[a] += 1
                ds[b] += 1
        return ds
    def objective(mask):
        return (mask.bit_count(), -sum(d*d for d in degrees(mask)))
    assert free(original)
    obj = objective(original)
    ds = degrees(original)
    D = 0
    terms = [0]*n
    hist = Counter()
    for i,j,f,_ in faces:
        bits = tuple((original >> k) & 1 for k in f)
        opposite = bits in [(1,0,0,1), (0,1,1,0)]
        contribution = int(sum(bits) == 0)-int(opposite)
        D += contribution
        terms[i] += 2*contribution
        terms[j] += 2*contribution
        hist['opposite_two' if opposite else str(sum(bits))] += 1
    assert terms == raw['directional_terms']
    assert D == raw['summary']['D'] and -obj[1] == raw['summary']['degree_energy']
    assert obj[0] == raw['summary']['edges'] and sum(terms) == 4*D
    legal_stars = 0
    stars_checked = 0
    equal_objective_stars = 0
    for v in range(N):
        own = [idx[tuple(sorted((v, v^(1<<i))))] for i in range(n)]
        outside = original & ~sum(1 << e for e in own)
        for take in range(1 << n):
            new = outside | sum(1 << e for i,e in enumerate(own) if (take >> i) & 1)
            stars_checked += 1
            if free(new):
                legal_stars += 1
                score = objective(new)
                assert score <= obj
                equal_objective_stars += score == obj
    directions = []
    for i in range(n):
        bit = 1 << i
        sites = [v for v in range(N) if not v & bit]
        Bside = [v for v in sites if v.bit_count() % 2]
        Aside = [v for v in sites if not v.bit_count() % 2]
        own_indices = {v: idx[v, v|bit] for v in sites}
        outside = original & ~sum(1 << k for k in own_indices.values())
        ownds = degrees(outside)
        outside_E = sum(d*d for d in ownds)
        added = {v: 2*(ownds[v]+ownds[v|bit]+1) for v in sites}
        def linked(a,b):
            if (a^b).bit_count() != 1:
                return False
            k = idx[tuple(sorted((a,b)))]
            l = idx[tuple(sorted((a|bit,b|bit)))]
            return bool((outside >> k)&1 and (outside >> l)&1)
        Aconf = {v: sum(1 << j for j,u in enumerate(Bside) if linked(v,u)) for v in Aside}
        best = (-1, -10**100)
        total_opts = 0
        for mask in range(1 << len(Bside)):
            take = [v for j,v in enumerate(Bside) if (mask >> j)&1]
            take.extend(v for v in Aside if not Aconf[v]&mask)
            score = (outside.bit_count()+len(take), -(outside_E+sum(added[v] for v in take)))
            if score > best:
                best, total_opts = score, 1
            elif score == best:
                total_opts += 1
        assert best == obj
        full_choice_count = 0
        if n <= 5:
            site_index = {v:j for j,v in enumerate(sites)}
            forbidden = [(1 << site_index[a]) | (1 << site_index[b])
                         for a,b in combinations(sites,2) if linked(a,b)]
            full_best = (-1, -10**100)
            full_optima = 0
            for mask in range(1 << len(sites)):
                full_choice_count += 1
                if any(mask & pair == pair for pair in forbidden):
                    continue
                take = [v for j,v in enumerate(sites) if (mask >> j)&1]
                score = (outside.bit_count()+len(take), -(outside_E+sum(added[v] for v in take)))
                if score > full_best:
                    full_best, full_optima = score, 1
                elif score == full_best:
                    full_optima += 1
            assert full_best == obj and full_optima == total_opts
        directions.append({'direction': i, 'opposite_parity_subsets': 1 << len(Bside),
                           'full_site_subsets_checked': full_choice_count,
                           'maximum_total_edges': best[0], 'minimum_energy_at_maximum': -best[1],
                           'equal_objective_completions': total_opts})
    return {'status':'PASS', 'n':n, 'source':path.name,
            'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'summary':{'edges':obj[0],'degree_energy':-obj[1],'D':D,
                       'directional_terms':terms,'degree_histogram':dict(sorted(Counter(ds).items())),
                       'face_histogram':dict(sorted(hist.items()))},
            'star_replacements_rebuilt':stars_checked,'legal_star_replacements':legal_stars,
            'equal_objective_star_replacements':equal_objective_stars,
            'directions':directions,
            'scope':'Direct finite graph and exact local optimality checks; no global edge-optimality claim.'}


if __name__ == '__main__':
    start=time.monotonic()
    source=ROOT/sys.argv[1]
    receipt=verify_file(source)
    receipt['seconds']=time.monotonic()-start
    receipt['checked_at_utc']=datetime.now(timezone.utc).isoformat()
    receipt['script_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    output=ROOT/(source.stem+'-direct-receipt.json')
    output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))
