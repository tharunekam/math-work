"""Replay marked plane 1 / point 39 for one registered signed native table."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zlib

ROOT = Path("research/lefttosolve/mo-460505/w102")
DEEP = ROOT / "bare-gluing/deeper"
STUDY = DEEP / "positive-323"
CASES = STUDY / "nonvector-plane-1/conditional-39"
SHORT = STUDY / "short-domain"
NATIVE = STUDY / "template-bank/joint-independent/global-cap/native-1334-seven.json"
MASK = STUDY / "global-vector-hosts/absolute-signed-629360.json"
MASK_SHA = "347fc295247830386d0f0f3ea5e92a7f22cf297d8a99a918ce48070072e23c2e"
MODELS = {62: [1379, 1380, 2748], 1233: [1158, 2525, 2526, 3893, 3894],
          1528: [531, 532, 1899, 1900, 3267, 3268]}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def get(path):
    return json.loads(path.read_bytes())

def put(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n")

def run(*parts):
    subprocess.run(list(map(str, parts)), check=True)

def prepare(work):
    work.mkdir(parents=True, exist_ok=True)
    mask = get(MASK)
    data = zlib.decompress(base64.b64decode(mask["bitmask_zlib_base64"], validate=True))
    assert digest(data) == mask["bitmask_sha256"] == MASK_SHA
    assert len(data) == 597872 and sum(b.bit_count() for b in data) == 629360
    (work / "mask.bin").write_bytes(data)
    fragments = zlib.decompress(base64.b64decode(get(SHORT / "nonvector-fragments.json")["data"], validate=True))
    assert digest(fragments) == "ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad"
    (work / "fragments.json").write_bytes(fragments)
    put(work / "exterior.json", [224, 707, 806, 1015, 1022, 1508, 1579])
    run(sys.executable, CASES / "prepare-signed-39.py", CASES, SHORT, SHORT / "conditional-forbidden-sums.json", work)
    run("g++", "-O3", "-std=c++17", CASES / "witness-39-bitset.cpp", "-o", work / "solver")

def classify(work, t, idx, limit, out):
    models = next(g["rows"] for g in get(NATIVE)["groups"] if g["signed_sum"] == t)
    assert sorted(m["signed_id"] for m in models) == MODELS[t]
    model = next(m for m in models if m["signed_id"] == idx)
    loc = work / f"{t}-{idx}"
    loc.mkdir()
    put(loc / "root.json", {"dir": 1334, "opts": [t], "native_model": model})
    run("node", CASES / "physical-signed-39.mjs", SHORT / "stabilized-hulls.mjs", SHORT / "direct-census.json",
        SHORT / "translated-census.json", work / "fragments.json", CASES / "signed-input-39.json", loc,
        loc / "root.json", work / "exterior.json", MASK)
    physical = loc / f"signed-{t}.json"
    run(sys.executable, CASES / "verify-signed-hulls.py", "--geometry", DEEP, "--canonical", ROOT / "constructions",
        "--fragments", work / "fragments.json", "--initial", CASES / "signed-input-39.json", "--physical", physical,
        "--mask", MASK, "--native-models", NATIVE, "--output", loc / "replay.json")
    replay = get(loc / "replay.json")
    row, status = None, "EXCLUDED"
    if replay["base_obstruction"] is None:
        conditional = loc / "conditional.txt"
        run(sys.executable, CASES / "make-conditional-data.py", work / "data.txt", physical, conditional)
        groups = [list(map(int, line.split())) for line in conditional.read_text().splitlines()]
        assert len(groups) == 6 and all(line[0] == len(line) - 1 for line in groups)
        assignments = dict(zip(groups[3][1::2], groups[3][2::2]))
        for d, s in model["signed_native_table"]:
            assert assignments.setdefault(d, s) == s
        signed = [x for p in sorted(assignments.items()) for x in p]
        groups[3] = [len(signed), *signed]
        conditional.write_text("".join(" ".join(map(str, r)) + "\n" for r in groups))
        run(work / "solver", conditional, work / "mask.bin", limit, 1, 1, loc / "result.tsv", t, t + 1)
        row = (loc / "result.tsv").read_text().split()
        assert row[0] == str(t)
        status = {"STATIC": "EXCLUDED", "EXCLUDED": "EXCLUDED", "UNRESOLVED": "NODE_LIMIT", "POSITIVE": "CANDIDATE"}[row[1]]
        if status == "CANDIDATE":
            assert row[42] == "S" and len(set(map(int, row[15:42]))) == 27
    raw = physical.read_bytes()
    assert digest(raw) == replay["physical_sha256"]
    put(out, {"sample": 323, "plane": 1, "required_point": 39, "signed_direction": 1334, "signed_sum": t,
              "native_id": idx, "node_limit": limit, "mask_sha256": MASK_SHA, "status": status,
              "physical_sha256": digest(raw), "physical_zlib_base64": base64.b64encode(zlib.compress(raw, 9)).decode(),
              "checked_physical": replay, "signed_search": row, "ambient_completion_proved": False})
    print(t, idx, status, flush=True)

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("--sum", type=int, choices=sorted(MODELS))
    p.add_argument("--id", type=int)
    p.add_argument("--nodes", type=int, default=1500000)
    p.add_argument("--output", type=Path)
    a = p.parse_args()
    if a.sum is None and a.id is None and a.output is None:
        prepare(a.work.resolve())
    elif a.id in MODELS.get(a.sum, []) and a.output is not None and a.nodes > 0:
        classify(a.work.resolve(), a.sum, a.id, a.nodes, a.output)
    else:
        p.error("supply a registered --sum, --id and --output together, or supply just the work directory")
