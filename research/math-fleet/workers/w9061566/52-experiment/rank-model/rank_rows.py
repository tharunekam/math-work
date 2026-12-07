"""Integer rank rows from the 17 disjoint admissible five-point prefix classes."""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
from check_spans import check

HERE = Path(__file__).resolve().parent
N = 328

def checked_text(name, digest):
    data = (HERE / name).read_bytes()
    assert sha256(data).hexdigest() == digest, name
    return data.decode()

@lru_cache(None)
def branch_data():
    data = checked_text('cap-prefix-branches16.tsv',
        '0be5f0255c1fbc0b793441fba8185501309936c38eebd4e60b3e31e0481021f2')
    out = []
    for line in data.splitlines()[1:]:
        prefix, first_missing, nodes = (tuple(map(int, part.split())) for part in line.split(';'))
        assert len(prefix)==5 and len(first_missing)==12 and len(nodes)==12
        assert prefix[0:2]==(0,1) and tuple(sorted(set(prefix)))==prefix
        # a_i is forced at or below the first missing of the preceding i-point prefix.
        # For i=17..25 use the published ranges and the cap obstruction in all extremizers.
        # The last three values use the unconditional finite envelope certificates.
        out.append((prefix, prefix + first_missing + (104,116,128,140,152,164,180,196,212,275,296,320)))
    assert len(out)==len(set(p for p,u in out))==17
    assert all(len(u)==29 and tuple(sorted(u))==u for p,u in out)
    return tuple(out)

@lru_cache(None)
def spacing():
    certs=json.loads((HERE/'span-certificates.json').read_text())
    return {entry['points']:check(entry)['min_diameter'] for entry in certs}

def make_row(tag, k, atoms):
    kind,*args=tag
    data=branch_data()
    if kind=='prefix_one':
        assert not args and k>=5
        return [(z,1) for z in atoms],1,1
    if kind in ('prefix_present','prefix_absent'):
        i,=args
        assert type(i) is int and 0<=i<=N
        if kind=='prefix_present':
            return [(z,1) for z,(p,_) in zip(atoms,data) if i in p]+[(i,-1)],0,1
        return [(z,1) for z,(p,_) in zip(atoms,data) if i<=p[-1] and i not in p]+[(i,1)],1,1
    if kind=='rank_window':
        first, t = args
        assert type(first) is int and type(t) is int
        width=spacing()[t]
        assert 0<=first<=N+1-width
        return [(a,1) for a in range(first,first+width)],t-1,1
    if kind=='prefix_count':
        end,=args
        assert type(end) is int and 0<=end<=N
        known=[(z,sum(u<=end for u in bounds[:k])) for z,(_,bounds) in zip(atoms,data)]
        return [(a,-1) for a in range(end+1)]+known,0,1
    raise ValueError(kind)

def initial_tags():
    data=branch_data()
    for i in range(1+max(p[-1] for p,u in data)):
        yield ['prefix_present',i]
        yield ['prefix_absent',i]
    for e in sorted({b for p,u in data for b in u}):
        yield ['prefix_count',e]

def violated_windows(x):
    prefix=[0.0]
    for v in x: prefix.append(prefix[-1]+v)
    for t,width in spacing().items():
        for i in range(N+2-width):
            if prefix[i+width]-prefix[i] > t-1+1e-7:
                yield ['rank_window',i,t]
