#!/usr/bin/env python3
"""Replay the entire order-27 comparison from a math-work Git clone and two sealed ZIPs."""
import argparse
import gzip
import hashlib
import io
import json
import math
from pathlib import Path
import subprocess
import tarfile
import tempfile
import zipfile

N = 27
NATIVE = "c0b68a617f60904420d33079e9376ef940361943"
OUTER = "c247d3ea744c31a064b4f4bf506dffd5758a732f"
WORKER = "research/math-fleet/workers/w853"
PROGRAM = "arithmetic/column-block-capacity"
ASYM = "research-notes/asymptotic"
NATIVE_ZIPS = {
    1: ("first.zip", "7cd6745e4717ba576b01cce7b2e2c1fc46c30f81e3360335dbc22fa1bd8dd875"),
    2: ("second.zip", "ec5556542fc1ed235c126efa85c2f429656490a560fb8a836c2549086bc537a4"),
}
OUTER_ARCHIVES = {
    "hybrid-first-3": "cc31f607c590e3b290c2f14145373cfdd962d62a3a80b1ccd46c9cb790f0e391",
    "hybrid-first-4": "3f550802d301f786a382f6572a5d6ccb5850120f612f4e76fe1cf63209a2a9a5",
    "hybrid-first-5": "19f8219cb2b271b91bb2619571d3acf96e2880f4c379e30efd252abe1434dd59",
    "hybrid-first-6": "5dfe5f1cd01eceb008e1ea9563f0a6d3574219f5aeea66504cb5155ddf625048",
    "first-7-to-26": "2e2d3e80278f6bb5eb476f33120471fa354f0320a5dbd421b0ad95e9335b1682",
}

def checked(test, explanation):
    if not test:
        raise ValueError(explanation)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def src(repo, rev, filename):
    return subprocess.check_output(["git", "-C", str(repo), "show", f"{rev}:{WORKER}/{filename}"])

def install(repo, rev, target, filenames):
    for filename in filenames:
        destination = target / filename
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(src(repo, rev, filename))

def run_node(script, *args):
    p = subprocess.run(["node", str(script), *map(str, args)], check=True, capture_output=True, text=True)
    return json.loads(p.stdout)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("--zip-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--receipts-only", action="store_true", help="check bytes, disjoint prefixes and receipts, without recomputing arithmetic")
    a = parser.parse_args()
    common = ["verify-prefix-shard.js", "tangent.js", "anchor-cut.js", "natural-cut.js",
              "four-block-certificate.js", "sparse-inner-minors.js", "colex-lower.js",
              "half-permanent.js"]
    tables = ["arithmetic/natural-normalized-21-169.json", "arithmetic/natural-occupancy-21-36.json"]
    total = strict = equal = leaves = packets = 0
    sectors = set()
    def account(prefix, receipt):
        nonlocal total, strict, equal, leaves, packets
        checked(receipt["n"] == N and receipt["first"] == prefix[0] and receipt["open"] == "0", "wrong or open receipt")
        checked(len(prefix) in (1, 2) and len(set(prefix)) == len(prefix) and all(1 <= d < N for d in prefix), "invalid prefix")
        checked(receipt.get("fixedPrefix", [receipt["first"]]) == prefix, "wrong receipt prefix")
        count = math.factorial(26 - len(prefix))
        identities = int(receipt["identity"])
        checked(identities in (0, 1) and int(receipt["strict"]) + identities == count, "incomplete prefix")
        checked(not identities or prefix == [1, 2], "identity outside natural prefix")
        for j in range(1, N):
            if j == prefix[0] or len(prefix) == 2 and j != prefix[1]:
                continue
            key = (prefix[0], j)
            checked(key not in sectors, "overlapping prefixes")
            sectors.add(key)
        total += count
        strict += int(receipt["strict"])
        equal += identities
        leaves += receipt["leaves"]
        packets += 1

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        old, current = root / "native", root / "outer"
        if not a.receipts_only:
            install(a.repository, NATIVE, old, tables + [PROGRAM + "/" + n for n in common])
            install(a.repository, OUTER, current, tables + [ASYM + "/reflection-scale-panel.json"] +
                    [PROGRAM + "/" + n for n in common + ["two-ended-permanent.js", "prefix-minimum-energy.js"]])
        for first, (name, digest) in NATIVE_ZIPS.items():
            data = (a.zip_dir / name).read_bytes()
            checked(sha(data) == digest, "native ZIP checksum")
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                index = json.loads(z.read("index.json"))
                checked([index["n"], index["first"], index["last"]] == [27, first, first], "wrong native index")
                checked(len(index["rows"]) == 25 and len(z.namelist()) == 51, "native archive size")
                before = (total, strict, equal)
                for row in index["rows"]:
                    name = row["filename"]
                    data = gzip.decompress(z.read(name))
                    packet = json.loads(data)
                    expected = json.loads(z.read(name + ".receipt.json"))
                    receipt = expected["receipt"]
                    checked(sha(data) == expected["uncompressedSHA256"] == row["uncompressedSHA256"], "native payload checksum")
                    checked(receipt == row["receipt"] and packet.get("fixedPrefix") == row["prefix"] == expected["prefix"], "native bindings")
                    checked(int(row["permutations"]) == math.factorial(24), "native packet capacity")
                    if not a.receipts_only:
                        file = root / "packet.json"
                        file.write_bytes(data)
                        checked(run_node(old / PROGRAM / "verify-prefix-shard.js", file) == receipt, "native arithmetic differs")
                    account(row["prefix"], receipt)
                checked((total-before[0],strict-before[1],equal-before[2]) == tuple(int(index[k]) for k in ("covered","strict","identity")), "native group sum")
        for name, digest in OUTER_ARCHIVES.items():
            relative = f"{PROGRAM}/order27/{name}"
            manifest = json.loads(src(a.repository, OUTER, relative + ".json"))
            data = src(a.repository, OUTER, relative + ".tar.gz")
            checked(sha(data) == digest == manifest["archive_sha256"], "outer archive checksum")
            before = (total, strict, equal)
            with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as t:
                members = {m.name.removeprefix("./"): m for m in t.getmembers() if m.isfile()}
                for key in sorted(k for k in members if k.endswith(".json.gz")):
                    data = gzip.decompress(t.extractfile(members[key]).read())
                    packet = json.loads(data)
                    expected = json.loads(t.extractfile(members[key[:-8] + ".receipt.json"]).read())
                    prefix = packet.get("fixedPrefix", [packet["first"]])
                    checked(expected["prefix"] == prefix and expected["sourceSHA256"] == sha(data), "outer payload checksum")
                    checked(packet["n"] == 27 and packet["analyticEnergy"] == "reflection-scale-panel", "outer certificate type")
                    if not a.receipts_only:
                        file = root / "packet.json"
                        file.write_bytes(data)
                        checked(run_node(current / PROGRAM / "verify-prefix-shard.js", file) == expected["receipt"], "outer arithmetic differs")
                    account(prefix, expected["receipt"])
            checked((total-before[0],strict-before[1],equal-before[2]) == tuple(int(manifest[k]) for k in ("covered","strict","identity")), "outer group sum")
    checked(len(sectors) == 650 and total == math.factorial(26) and strict == total-1 and equal == 1, "order 27 incomplete")
    checked((packets, leaves) == (146, 26113), "unexpected partition totals")
    print(json.dumps({"n":N,"certificates":packets,"certifiedLeaves":leaves,"orderedTwoBandPrefixes":len(sectors),"total":str(total),"strict":str(strict),"identity":str(equal),"open":"0","arithmeticMode":"sealed receipts" if a.receipts_only else "fresh normal verifier"}))
if __name__ == "__main__":
    main()
