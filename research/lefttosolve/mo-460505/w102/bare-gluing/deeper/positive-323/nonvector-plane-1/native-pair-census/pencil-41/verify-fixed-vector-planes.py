"""Rebuild the forced pencils and enumerate exact covers of each 13-direction signed plane."""
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path("research/lefttosolve/mo-460505/w102")
STUDY = ROOT / "bare-gluing/deeper/positive-323"
sys.path.insert(0, str((ROOT / "bare-gluing/deeper").resolve()))
import verify_wide

neg = lru_cache(None)(verify_wide.neg)
add = lru_cache(131072)(verify_wide.add)
sub = lru_cache(131072)(verify_wide.sub)
rep = lru_cache(None)(verify_wide.rep)
SOURCE = STUDY / "nonvector-plane-1/native-pair-census/pencil-41/four-vector-planes.json"
SEEDS = {3038:[0,11,1548],3430:[0,11,79],3447:[0,16,375],3502:[0,29,55]}

def arms(d, t):
    z = sub(t, d)
    return {rep(d), rep(z), rep(sub(z, d))}

def hull(seed, D):
    queue = list(seed)
    seen = set(queue)
    for i, a in enumerate(queue):
        for j in range(i):
            b = queue[j]
            d = rep(sub(a,b))
            if d in D:
                z = sub(D[d], add(a,b))
                if z not in seen:
                    seen.add(z)
                    queue.append(z)
    return seen

def force_pencil(row, native):
    t = row["t"]
    line = {1784,1860,sub(t,add(1784,1860))}
    assert len(line) == 3 and rep(sub(1784,1860)) == 41 and row["implied_orbits"] == []
    fixed = dict(native)
    for d in arms(41,t):
        assert fixed.setdefault(d,t) == t
    blocks = {}
    def group(x):
        return blocks.setdefault(x, {x})
    def merge(a,b):
        assert a not in line and b not in line
        A,B = group(a),group(b)
        assert A is not B
        for p in B:
            blocks[p] = A
        A.update(B)
    for kind,*v in row["ops"]:
        if kind in ("line-join","same-join"):
            a,b,c = v
            assert a != b and add(a,add(b,c)) == fixed[rep(sub(a,b))]
            if kind == "line-join":
                assert a in line
                merge(b,c)
            else:
                assert a not in line and b not in line and group(a) is group(b)
                merge(a,c)
        elif kind == "fragment":
            idx,h,a,b,x,y = v
            copro = {add(z,h) for z in hull(SEEDS[idx], native)}
            assert a in line and b in line and a != b and {a,b,x,y} <= copro
            merge(x,y)
        else:
            raise ValueError(kind)
    component = set(row["marked"])
    assert group(row["marked"][0]) == component and len(component | line) == len(component)+3
    return line|component

def local_tables(H, native, t):
    dirs = {rep(d) for d in H if d}
    assert len(H) == 27 and 0 in H and len(dirs) == 13 and all(add(x,y) in H for x in H for y in H)
    fixed = {d:s for d,s in native.items() if d in dirs}
    fixed[41] = t
    candidates = {d:[] for d in dirs}
    for s in H:
        for d in dirs:
            if s in (d,neg(d)):
                continue
            orbit = arms(d,s)
            if d != min(orbit) or any(x in fixed and fixed[x] != s for x in orbit):
                continue
            for x in orbit:
                candidates[x].append((s,orbit))
    complete = []
    def search(rest, cover):
        if not rest:
            complete.append(cover)
            return
        first = min(rest)
        for s,orbit in candidates[first]:
            if orbit <= rest:
                search(rest-orbit, {**cover, **dict.fromkeys(orbit,s)})
    search(dirs,{})
    passing = []
    for D in complete:
        for a,b in combinations(sorted(H-{0}),2):
            if D[rep(sub(a,b))] != add(a,b) and len(hull((0,a,b),D)) != 27:
                break
        else:
            passing.append(D)
    return complete, passing

def main():
    cert = json.loads(SOURCE.read_bytes())
    raw = verify_wide.source_table(ROOT/"constructions",323)
    native = {rep(d):s for d,s in raw.items()}
    assert len(native) == 109
    holes = {rep(s) for s in native.values() if s}
    nonshort = set(json.loads((STUDY/"short-domain/direct-census.json").read_bytes())["excluded_short_directions"])
    assert 404 in nonshort
    forced = {r["t"]:force_pencil(r,native) for r in cert["pencil_cases"]}
    logs = []
    for rec in cert["vector_plane_cases"]:
        t = rec["t"]
        assert forced[t] == set(rec["physical"])
        H = {sub(x,1784) for x in forced[t]}
        assert H == set(rec["vector_space"])
        all_tables, local = local_tables(H,native,t)
        assert len(all_tables) == rec["complete_steiner_tables"] == 117
        expected = {tuple(tuple(v) for v in item["table"]):item["reason"] for item in rec["obstructions"]}
        assert len(local) == len(expected) == 6
        for D in local:
            k = tuple(sorted(D.items()))
            reason,d,*extra = expected[k]
            assert D[d] == 0
            if reason == "hole-of-native-long":
                assert d in holes
            else:
                assert reason == "certified-nonshort" and d == 404 and d in nonshort
        logs.append((t, len(all_tables), len(local)))
    assert sorted(forced) == [55,337,349,1775,1833]
    assert len(forced[1775]) == 21 and len(logs)==4
    print(json.dumps({"excluded_values":[r[0] for r in logs],"tables_per_value":logs,"remaining_conditional_21_points":21}))

if __name__ == "__main__":
    main()
