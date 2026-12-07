"""Replay bare signed conjunctions in F3^7 independently of all native-host choices.

Usage: python3 verify-bare-2784.py PACKET FLAGS_DIR FIXED_HOST_QUOTIENT ABS638214 PRIOR73237 [OUT_TSV]
Input paths are ordinary JSON files. FLAGS_DIR holds bare-physical-flags-{0,1150,2300,3450}.json.
The final TSV lists only new conjunctions, in lexicographic order.
"""
import base64
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys
import zlib


def load(path):
    return json.loads(Path(path).read_bytes())


def integers(data):
    offset = 0
    while offset < len(data):
        value = 0
        for shift in range(0, 35, 7):
            assert offset < len(data)
            digit = data[offset]
            offset += 1
            value |= (digit & 127) << shift
            if digit < 128:
                yield value
                break
        else:
            raise ValueError("oversized unsigned integer")


def prior_clauses(previous):
    source = iter(integers(base64.b64decode(previous["packed_base64"], validate=True)))
    dictionary, total = [], 0
    for _ in range(next(source)):
        total += next(source)
        dictionary.append(total)
    assert len(dictionary) == len(set(dictionary)) == 9944
    rows, prev = [], []
    for _ in range(previous["clauses"]):
        prefix, size = next(source), next(source)
        assert prefix <= len(prev) and size > 0
        part = prev[:prefix]
        value = part[-1] if part else 0
        for _ in range(size):
            value += next(source)
            part.append(value)
        assert part == sorted(set(part))
        rows.append(tuple(dictionary[i] for i in part))
        prev = part
    assert next(source, None) is None
    assert rows == sorted(set(rows)) and len(rows) == 73237
    payload = "".join(f"{len(r)} " + " ".join(map(str, r)) + "\n" for r in rows).encode()
    assert sha256(payload).hexdigest() == "aaa458dce4d2cd73e143f15e0dbd082694136313f0ef515b61cced7e7130cfd6"
    return set(rows) | {tuple(r) for r in previous["separate_later_clauses"]["literal_sets"]}


def ternary_add(a, b):
    out, power = 0, 1
    for _ in range(7):
        a, u = divmod(a, 3)
        b, v = divmod(b, 3)
        out += (u + v) % 3 * power
        power *= 3
    return out


negative = [ternary_add(x, x) for x in range(2187)]
@lru_cache(maxsize=65536)
def axis(x, y):
    a = ternary_add(x, negative[y])
    return min(a, negative[a])


@lru_cache(maxsize=65536)
def code(d, t):
    return 2187 * min(d, axis(d, t), axis(d, negative[t])) + t


def bare_signed(catalogue):
    result = {1: 0}
    for triple in catalogue["specification"]:
        p = []
        for j, row in enumerate(triple):
            x = 0
            for digit in catalogue["rows"][row]:
                x = 3*x + digit
            p.append(3*x + (catalogue["phases"][row] + (j == 2)) % 3)
        t = ternary_add(p[0], ternary_add(*p[1:]))
        for x, y in combinations(p, 2):
            assert result.setdefault(axis(x, y), t) == t
    assert len(result) == 109
    return result


def main():
    packet, flags_dir, cat, absolute, previous, *output = sys.argv[1:]
    p, a = load(packet), load(absolute)
    obj = iter(integers(base64.b64decode(p["packed_base64"], validate=True)))
    assert sha256(base64.b64decode(p["packed_base64"])).hexdigest() == p["packed_sha256"]
    flags = b"".join(zlib.decompress(base64.b64decode(
        load(Path(flags_dir) / f"bare-physical-flags-{i}.json")["flags_zlib_base64"], validate=True))
        for i in (0,1150,2300,3450))
    assert len(flags) == 3481*2187
    assert sha256(flags).hexdigest() == p["original_coordinate_flags_sha256"] == "ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0"
    abs_mask = zlib.decompress(base64.b64decode(a["bitmask_zlib_base64"], validate=True))
    assert sha256(abs_mask).hexdigest() == p["absolute_bitmask_sha256"] == a["bitmask_sha256"]
    assert sum(k.bit_count() for k in abs_mask) == 638214
    bare = bare_signed(load(cat)["catalogue"])
    old = prior_clauses(load(previous))
    assert len(old) == p["prior_conjunctions"] == 73239
    def seq():
        return [next(obj) for _ in range(next(obj))]
    size = next(obj)
    total, counts, grades = 0, Counter(), Counter()
    proved = []
    for _ in range(size):
        cells = tuple(seq())
        assert cells == tuple(sorted(set(cells))) and cells
        assert all(code(*divmod(v,2187))==v for v in cells)
        assert all(not (abs_mask[v//8] >> (v%8)) & 1 for v in cells)
        assert all(s not in old for k in range(1,len(cells)+1) for s in combinations(cells,k))
        world, nkeys = next(obj), next(obj)
        keys = [(next(obj), next(obj)) for _ in range(nkeys)]
        assert world >= 0 and keys
        f, tag = next(obj), next(obj)
        assert 0 <= f < 3481 and tag in (0,1)
        start, final = set(seq()), seq()
        assert all(0 <= x < 2187 and flags[2187*f+x]==1 for x in start)
        used = set()
        joins = next(obj)
        for _ in range(joins):
            x,y,d,t,z = (next(obj) for _ in range(5))
            assert x in start and y in start and len({x,y,z})==3
            assert 0<=z<2187 and axis(x,y)==d and ternary_add(x,ternary_add(y,z))==t
            if d not in bare:
                used.add(code(d,t))
            else:
                assert bare[d]==t
            start.add(z)
        assert used==set(cells) and set(final)<=start
        if tag:
            assert len(final)==1 and flags[f*2187+final[0]]==2
        else:
            assert len(set(final))>=28
        old.add(cells)
        proved.append(cells)
        total += joins
        grades[len(cells)] += 1
        counts["exterior" if tag else "capacity"] += 1
    assert next(obj,None) is None
    assert [len(r) for r in proved] == sorted(len(r) for r in proved)
    assert size==p["proven_new_clauses"]==2784 and total==p["retained_joins"]==30660
    assert counts==p["terminal_counts"] and dict(grades)=={int(k):v for k,v in p["size_histogram"].items()}
    tsv="".join(f"{len(r)} " + " ".join(map(str,r)) + "\n" for r in sorted(proved)).encode()
    if output:
        Path(output[0]).write_bytes(tsv)
    print(json.dumps(dict(verified=len(proved), signed_joins=total, terminals=dict(counts),
                          lengths=dict(grades), prior=73239, absolute_cells=638214,
                          canonical_new_TSV_sha256=sha256(tsv).hexdigest()),sort_keys=True))


if __name__ == "__main__":
    main()
