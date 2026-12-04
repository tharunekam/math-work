#!/usr/bin/env python3
"""Independent verifier for full26-probe TSVs; only REJECT_VERIFIED is decisive.
Usage: python3 full26-verify.py full26-candidates.txt one-or-more.tsv
"""
import hashlib
import sys
from pathlib import Path
N = 1 << 26
M = N - 1
def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
def poly_rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a
def poly_gcd(a, b):
    while b:
        a, b = b, poly_rem(a, b)
    return a
def mul(a, b, poly):
    # Form the full un-reduced polynomial product as a Python integer, then
    # perform long division. The search's log tables and interleaved-reduction
    # multiplication are not used.
    z = 0
    while b:
        low = b & -b
        z ^= a << (low.bit_length() - 1)
        b -= low
    return poly_rem(z, poly)
def power(x, e, poly):
    # Left-to-right exponentiation, separate from the C++ right-to-left routine.
    z = 1
    for v in bin(e)[2:]:
        z = mul(z, z, poly)
        if v == "1":
            z = mul(z, x, poly)
    return z
def check_field(poly):
    if poly.bit_length() != 27 or not poly & 1:
        raise ValueError("wrong polynomial shape")
    if power(2, N, poly) != 2:
        raise ValueError("failed Frobenius final test")
    for p in (2, 13):
        if poly_gcd(power(2, 1 << (26 // p), poly) ^ 2, poly) != 1:
            raise ValueError("reducible field polynomial")
    for p in (3, 2731, 8191):
        if power(2, M // p, poly) == 1:
            raise ValueError("generator has a proper order")
def expect(ok, msg):
    if not ok:
        raise ValueError(msg)
def verify_file(path, candidates, all_indices):
    data = path.read_bytes()
    meta = {}
    rows = []
    for line in data.decode("ascii").splitlines():
        if line.startswith("# "):
            k, v = line[2:].split("\t", 1)
            expect(k not in meta, "duplicate metadata key")
            meta[k] = v
        elif line.startswith("index\t"):
            expect(line == "index\texponent\tstatus\tpairs_checked\toutput\tpair_x\tpair_y\tpair_z", "invalid header")
        else:
            chunks = line.split("\t")
            expect(len(chunks) == 8, "bad row")
            rows.append((int(chunks[0]), int(chunks[1]), chunks[2], *(int(v) for v in chunks[3:])))
    expect(meta["schema"] == "A401119-full26-probe-v1", "bad schema")
    pp = int(meta["poly_decimal"]); check_field(pp)
    mode = meta["mode"]
    count, shard = int(meta["count"]), int(meta["id"])
    limit = int(meta["sample_limit"])
    expect(0 < count <= len(candidates) and 0 < limit <= 2**20, "bad resource bounds")
    if mode == "benchmark":
        expect(shard == 0, "bad benchmark id")
        expected = [(2*j+1)*len(candidates)//(2*count) for j in range(count)]
    elif mode == "shard":
        expect(0 <= shard < count, "bad shard id")
        expected = list(range(shard, len(candidates), count))
    else:
        raise ValueError("bad mode")
    expect(len(expected) == int(meta["scheduled"]), "scheduled count mismatch")
    expect([r[0] for r in rows] == expected[:len(rows)], "wrong row selection/order")
    nreject = 0
    partial = 0
    for idx, d, status, checked, b, x, y, z in rows:
        expect(idx not in all_indices, "duplicate input class across supplied files")
        all_indices.add(idx)
        expect(d == candidates[idx], "exponent disagrees with pinned inventory")
        expect(0 < checked <= limit, "reported sample count out of range")
        if status == "UNRESOLVED_AFTER_SAMPLE":
            expect(checked == limit and (b, x, y, z) == (0, 0, 0, 0), "bad unresolved row")
            partial += 1
            continue
        expect(status == "REJECT_VERIFIED", "unrecognized status")
        six = {x,x^1,y,y^1,z,z^1}
        expect(len(six) == 6 and min(six) >= 0 and max(six) < N and 0 <= b < N, "invalid six-input witness")
        for p in (x,y,z):
            expect(power(p, d, pp) ^ power(p ^ 1, d, pp) == b, "failed polynomial replay")
        nreject += 1
    expect(len(rows) == int(meta["processed"]), "processed mismatch")
    expect(len(expected)-len(rows) == int(meta["unprocessed"]), "unprocessed mismatch")
    expect(nreject == int(meta["rejected"]) and partial == int(meta["unresolved_after_sample"]), "outcome count mismatch")
    expect(sum(r[3] for r in rows) == int(meta["pairs_evaluated"]), "pair count mismatch")
    return (nreject,partial,len(expected)-len(rows),git_blob(data))
def main():
    if len(sys.argv)<3:
        raise ValueError("expected candidates and TSVs")
    raw = Path(sys.argv[1]).read_bytes()
    expect(git_blob(raw) == "503ff7fa89c02e3bf747cacbb9491ee00a603757", "candidate blob mismatch")
    candidates=[int(s) for s in raw.decode("ascii").splitlines()]
    expect(len(candidates)==39359 and candidates==sorted(set(candidates)), "bad candidate inventory")
    indices=set(); total=[0,0,0]
    for filename in sys.argv[2:]:
        path=Path(filename)
        a,b,c,h=verify_file(path,candidates,indices)
        total=[x+y for x,y in zip(total,(a,b,c))]
        print(f"FILE {path.name} git_blob={h} rejected={a} unresolved_after_sample={b} scheduled_unprocessed={c}")
    print(f"PASS verified_rejections={total[0]} independent_full_powers={6*total[0]} unresolved_after_sample={total[1]} scheduled_unprocessed={total[2]} inventory_not_represented={len(candidates)-len(indices)}")
    print("Scope: rejections only. No DU4-positive certificate, all-d theorem, or Lean checker receipt.")
if __name__=="__main__":
    main()
