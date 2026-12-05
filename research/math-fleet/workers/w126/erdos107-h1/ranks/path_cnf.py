"""Extend geometric CNF with prefix and suffix chain witnesses at ordered pairs.

A k-point prefix ends in the indicated pair; a suffix starts there. Each asserted
edge extends a same-color chain by one point. A prefix and a suffix at the same
pair concatenate with exactly two shared points, so reaching the forbidden
length gives a binary exclusion at that pair.
"""
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'geometry-h1'))
from geometric_cnf import instance as geometric_instance


def instance(mode='both', signs=True, packet=True):
    base, original = geometric_instance()
    vertices = range(16)
    variables = base.copy()
    lookup = {key: i for i, key in enumerate(variables, 1)}
    rows = [(key, clause) for key, clause in original if (key[0] != 'unit' or signs)
            and (key[0] != 'packet' or packet)
            and (key[0] not in ('noTrue5', 'noFalse6') or mode.endswith('+'))]
    sides = ('prefix', 'suffix') if mode.startswith('both') else (mode.rstrip('+'),)
    for side in sides:
        for bit, forbidden in [(True,5), (False,6)]:
            for k in range(3,forbidden):
                for b,c in combinations(vertices,2):
                    if (b >= k-2 if side == 'prefix' else 15-c >= k-2):
                        key = (side,bit,k,b,c)
                        variables.append(key)
                        lookup[key] = len(variables)

    for side in sides:
        for bit,forbidden in [(True,5), (False,6)]:
            for a,b,c in combinations(vertices,3):
                literal = lookup['color',a,b,c] * (1 if bit else -1)
                prior, after = ((a,b),(b,c)) if side == 'prefix' else ((b,c),(a,b))
                for length in range(2,forbidden):
                    prev = lookup.get((side,bit,length,*prior))
                    if length>2 and prev is None:
                        continue
                    nxt = lookup.get((side,bit,length+1,*after))
                    assert nxt is not None or length+1 == forbidden
                    clause = [-literal]
                    if prev is not None: clause.append(-prev)
                    if nxt is not None: clause.append(nxt)
                    rows.append(((side,bit,length,a,b,c), tuple(clause)))
    if len(sides)==2:
        for a,b in combinations(vertices,2):
            for bit,forbidden in [(True,5),(False,6)]:
                for left in range(3,forbidden):
                    right = forbidden+2-left
                    pref = lookup.get(('prefix',bit,left,a,b))
                    suff = lookup.get(('suffix',bit,right,a,b))
                    if pref and suff:
                        rows.append((('concat',bit,left,right,a,b),(-pref,-suff)))
    return variables,rows
