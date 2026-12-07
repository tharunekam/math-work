#!/usr/bin/env python3
"""Recover each D33 support-24 model's exhaustive disjoint-world boundary."""
import argparse
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy

read = lambda path: json.loads(path.read_bytes())
def recover(study, bank_file, rules_file, proof):
    source = study / "forest-derived-bare-clauses/project-native-worlds-lowmem.py"
    geo = runpy.run_path(str(source))
    N, add, rep, opp, code = (geo[x] for x in ("N", "add", "rep", "opp", "code"))
    census = read(study / "forest-derived-bare-clauses/native-213-group471-1660.json")
    clause_file = study / "forest-derived-bare-clauses/combined-471.json"
    assert sha256(clause_file.read_bytes()).hexdigest() == census["clauses_sha256"]
    assert sha256(rules_file.read_bytes()).hexdigest() == census["rules_sha256"]
    fields = {}
    def bit(key):
        if key not in fields:
            fields[key] = 1 << len(fields)
        return fields[key]
    clauses = [sum({bit(code(d,t)) for d,t in item["extra_signed_families"]})
               for item in read(clause_file)["records"]]
    assert len(clauses) == 471
    arrows = defaultdict(set)
    for line in rules_file.read_text().splitlines():
        if line.startswith("I "):
            _, a, b = line.split()
            arrows[code(*divmod(int(a),N))].add(code(*divmod(int(b),N)))
    @lru_cache(maxsize=None)
    def consequences(x):
        term = 0
        seen, queue = {x}, [x]
        while queue:
            a = queue.pop()
            term |= fields.get(a, 0)
            for b in arrows.get(a, ()):
                if b not in seen:
                    seen.add(b); queue.append(b)
        return term
    def signed_flags(pairs):
        result = 0
        for d, t in pairs:
            result |= consequences(code(d,t))
        return result

    by_support = [dict() for _ in range(36)]
    bits = [dict() for _ in range(36)]
    canonical_rows = []
    for row in bank_file.read_text().splitlines():
        s, i, *numbers = map(int, row.split())
        cells = sorted(zip(numbers[::2],numbers[1::2]))
        assert len(cells) == 13 and i not in by_support[s]
        canonical_rows.append((s, i, *(value for p in cells for value in p)))
        by_support[s][i] = dict(cells); bits[s][i] = signed_flags(cells)
    payload = "".join(" ".join(map(str,row))+"\n" for row in sorted(canonical_rows)).encode()
    assert sha256(payload).hexdigest() == "5b10eb2d1a8e0fc63fb54faab7f3826028a38619a4457243660ede8fedc74b7b"
    spec = read(study.parents[1] / "fixed-host-quotient.json")
    primary = spec["primary_tables"][0]; cat = spec["catalogue"]; original = {(1,0)}
    for tri in cat["specification"]:
        points = []
        for j, i in enumerate(tri):
            x = 0
            for digit in cat["rows"][i]: x = 3*x + digit
            points.append(3*x+(cat["phases"][i]+(j==2))%3)
        t = add(points[0],add(points[1],points[2]))
        original.update((rep[add(x,opp[y])],t) for x,y in combinations(points,2))
    assert len(original) == 109
    known_base = signed_flags(original) | signed_flags(primary)
    all_bits = (1 << len(fields)) - 1
    cases = read(study.parents[1] / "primary-1660-native-35.json")["cases"]
    old = {r["original"]:r for r in read(study / "after-153/secondary-disjunction-1660-190.json")["sources"]}
    worlds = {}
    for claim in census["worlds"]:
        i, native = claim["index"], claim["id"]; prev = old[i]
        assert prev["native"] == native
        if prev.get("root_path"):
            file = study / prev["root_path"]
            assert sha256(file.read_bytes()).hexdigest() == prev["root_sha256"]
            raw = read(file)["receipt"]["remaining_all_options"]
            domain = [set(r) & set(by_support[s]) for s,r in enumerate(raw)]
        else:
            domain = [set(v) for v in by_support]; domain[19] = {native}
        assert list(map(len,domain)) == claim["original_counts"]
        known = known_base | signed_flags(cases[i]["cells"])
        while True:
            need = {c & ~known for c in clauses}; assert 0 not in need
            cache = {}
            def allowed(v):
                if v not in cache: cache[v] = not any(v & q == q for q in need)
                return cache[v]
            domain = [{j for j in ids if allowed(bits[s][j])} for s,ids in enumerate(domain)]
            assert all(domain)
            facts = known
            for s, ids in enumerate(domain):
                common = all_bits
                for j in ids:
                    common &= bits[s][j]
                    if not common: break
                facts |= common
            if facts == known: break
            known = facts
        assert list(map(len,domain)) == claim["counts"]
        worlds[i] = domain
    assert len(worlds) == 60
    native_mask = bytearray(597872)
    for s in range(36):
        for i in set.union(*(v[s] for v in worlds.values())):
            for d,t in by_support[s][i].items():
                j = d*N+t; native_mask[j//8] |= 1 << (j%8)
    assert sha256(native_mask).hexdigest() == census["native_possible_sha256"]
    assert sorted(set.union(*(v[24] for v in worlds.values()))) == [r["id"] for r in proof["records"]]

    fixed_shorts = {1, *(d for d,t in primary if t == 0)}
    def compatible(h, q):
        shared = h.keys() & q.keys()
        if any(h[d] != q[d] for d in shared): return False
        if 1 < len(shared) < 13 or (len(shared)==1 and h[next(iter(shared))] != 0): return False
        shorts = fixed_shorts | {d for d in q if q[d]==0} | {d for d in h if h[d]==0}
        return not any(rep[add(a,b)] in shorts or rep[add(a,opp[b])] in shorts for a,b in combinations(shorts,2))
    result = []
    for r in proof["records"]:
        if r["status"] != "unclassified": continue
        source = sorted(i for i,w in worlds.items() if r["id"] in w[24])
        assert source
        h = dict(r["table"]); assert h == by_support[24][r["id"]]
        opts = []
        for s in set(range(36)) - {7,19,24}:
            before = sorted(set.union(*(worlds[i][s] for i in source)))
            after = [j for j in before if compatible(h,by_support[s][j])]
            opts.append((len(after),s,after,before))
        _, s, after, before = min(opts)
        result.append({"id":r["id"],"worlds":source,"support":s,"ids":after,"before_geometric":before})
    return result

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("study","bank","rules","corpus","output"): parser.add_argument(field,type=Path)
    args = parser.parse_args()
    ans = recover(args.study,args.bank,args.rules,read(args.corpus))
    assert len(ans)==119 and sum(len(r["ids"]) for r in ans)==14729
    with args.output.open("x") as stream: json.dump(ans,stream,separators=(",",":"));stream.write("\n")
    print(json.dumps({"supports":36,"source_worlds":60,"conditional_roots":119,"eligible_pairs":14729}))
