"""Certify a universal sixth-level ternary fiber cap over every primitive cofactor prime."""
import argparse
import hashlib
import json
import subprocess
from itertools import groupby
from pathlib import Path

def verified_input(path, sha):
    raw = path.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == sha
    return json.loads(raw)

def certify_modulus(modulus, raw, executable, batches):
    roots = sorted(x % modulus for x in raw)
    maximum = max(sum(1 for _ in group) for _, group in groupby(roots))
    assert maximum <= batches, (len(str(modulus)), maximum)
    records = []
    for index in range(batches):
        portion = roots[index::batches]
        assert all(a < b for a, b in zip(portion, portion[1:]))
        material = (str(len(portion)) + "\n" + "\n".join(map(str, portion)) + "\n").encode()
        result = subprocess.run([executable, str(modulus)], input=material, capture_output=True, check=True)
        factor = int(result.stdout)
        records.append([index, len(portion), hashlib.sha256(material).hexdigest(), str(factor)])
        if factor != 1:
            assert 1 < factor < modulus and modulus % factor == 0
            children = [certify_modulus(d, raw, executable, batches) for d in sorted(set((factor, modulus // factor)))]
            return {"modulus": str(modulus), "max_equal": maximum, "batches": records, "children": children}
    return {"modulus": str(modulus), "max_equal": maximum, "batches": records, "children": []}

def run(period, index, executable, location, batches):
    primitive = verified_input(location.parent / "third-largest/joint-census/residue-covers/coupled-ternary-primitive-parts.json", "0b8ff3c7cd3b29198687cb9d1c0f43dc4ed0b299")
    refined = verified_input(location / "exceptional-periods-refined.json", "6c5352a4d7b1346318c7849f3f76a3979161eff6")
    prior = verified_input(location / "two-exceptions-three.json", "b32b54d384e2719d3d4bc49cf40cd3787c933605")
    row = next(r for r in primitive["items"] if r["true_period"] == period)
    q = 3 ** row["j"]
    assert q == 729 and period in (4374, 8748)
    rem = int(row["residual"])
    previous = next(r for r in refined["ternary"]["rows"] if r["D"] == period)
    for entry in previous["details"]:
        p = int(entry["piece"])
        assert p > 1 and rem % p == 0
        while rem % p == 0:
            rem //= p
    cutoff = next(r for r in prior["scans"] if r["D"] == period)
    assert cutoff["B"] == 2 ** 38 and all(not seq["hits"] for seq in cutoff["seq"])
    assert cutoff["fresh"] == (24 if period == 4374 else 22)
    assert pow(cutoff["B"] + 1, cutoff["fresh"] + 1) > rem
    f = [0, 1]
    for _ in range(2, max(12*q, period+2)):
        f.append((f[-1]+f[-2]) % rem)
    assert f[period:period+2] == [0, 1]
    x = [tuple(sorted(f[2*h+12*i] for i in range(q))) for h in range(6)]
    y = [tuple(sorted(pow(f[2*g+12*j], 2, rem) for j in range(q))) for g in range(6)]
    share_x = [x.index(u) for u in x]
    share_y = [y.index(v) for v in y]
    maps = {"period": period, "index": index, "q": q, "cap": batches, "slots": cutoff["fresh"], "x": share_x, "y": share_y, "checks": []}
    if share_x[index] != index:
        return maps
    for g in sorted(set(share_y)):
        raw = [(a+b) % rem for a in x[index] for b in y[g]]
        tree = certify_modulus(rem, raw, executable, batches)
        maps["checks"].append({"h": index, "g": g, "points": len(raw), "tree": tree})
        print("completed", period, index, g, len(raw), flush=True)
    return maps

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("period", type=int, choices=[4374,8748])
    parser.add_argument("index", type=int, choices=range(6))
    parser.add_argument("executable", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--batches", type=int, default=96)
    args = parser.parse_args()
    assert 35 <= args.batches <= 128
    artifact = run(args.period, args.index, str(args.executable.resolve()), Path(__file__).resolve().parent, args.batches)
    args.output.write_text(json.dumps(artifact, separators=(",", ":")) + "\n")
