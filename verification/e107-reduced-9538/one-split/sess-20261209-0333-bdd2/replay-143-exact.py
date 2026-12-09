#!/usr/bin/env python3
"""Rebuild the recorded 143-word proof from immutable math-work inputs.

Run from an empty directory: python3 replay-143-exact.py REPO [HYBRID_SOURCE].
Supply --sources-only to check the 135 source hashes without running Lean.
Default mode calls stock Lean 4.33.1 and leanchecker separately for every module.
Node.js is required only when regenerating the optional hybrid input.
"""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tarfile

SESSION = "sess-20261209-0333-bdd2"
BASE = "verification/e107-reduced-9538"
FIRST = f"{BASE}/packed-unit-cases/{SESSION}"
EXTRA = f"{BASE}/one-split/{SESSION}"
PARTITION = f"{BASE}/optimized-decisions/{SESSION}/partitioned"
ORIGINAL = "5fefbeb63f7ea739a4251fd308abdab91d36c05b"
LEAN_REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
CANDIDATE = "af6d6b48dae8b7fcdbd35a570a155189585e9195ecea82a47cf3abfbc35a88c8"
AGGREGATE = "b216aba8169e5babb770e688bd2209c2ab87ebef7e252b3a26cf2a3e0ea3da8d"

def require(condition, message):
    if not condition:
        raise ValueError(message)

def checked(data, expected, label):
    actual = hashlib.sha256(data).hexdigest()
    require(actual == expected, f"{label}: expected {expected}, found {actual}")
    return data

def run(args, **options):
    subprocess.run([str(a) for a in args], check=True, **options)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("hybrid_source", nargs="?", type=Path)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    repo, out = args.repo.resolve(), Path.cwd()
    supplied = args.hybrid_source.resolve() if args.hybrid_source else None
    require(not any(out.iterdir()), "Run in an empty output directory")
    require(sys.flags.optimize == 0, "Source generators require Python assertions")
    os.environ.pop("PYTHONOPTIMIZE", None)

    def material(path, digest, revision=None):
        local = repo / path
        if revision is None and local.is_file():
            data = local.read_bytes()
        else:
            data = subprocess.check_output(["git", "-C", repo, "show", f"{revision or 'HEAD'}:{path}"])
        return checked(data, digest, path)

    lower = json.loads(material(f"{FIRST}/split-receipt.json", "80d0da9dbe50e90cf36362daa60f7c0fb33fd86ea98d4e0f24ac7268ca823787"))
    proof = json.loads(material(f"{EXTRA}/final-143-verification.json", "29b651dae2bed024086fb33e375389d4d441f2a733716461caa856cf8ed30566"))
    prior = json.loads(material(f"{EXTRA}/native-split-receipt.json", "0fd2a162c4c2c515061edc589b22e43df36ad3e94e8eec526ce27bde586d581d"))
    blob = checked(base64.b64decode(prior["archive_base64"], validate=True), "1d78de63a0e2213b164c5290f87dc73d346398501f0cf4779aa7f92bfb51ffc5", "archived split inputs")
    with tarfile.open(fileobj=io.BytesIO(blob), mode="r:gz") as tar:
        def read(name):
            return tar.extractfile(name).read()
        generator = read("verify-splits.py")
        (out / "assemble-143.py").write_bytes(read("assemble-143.py"))
        word_source = read("extra-first/PackedCaseWords.lean")
        packets = [("first.json", read("extra-first/first.json"), 1),
                   ("remaining.json", read("extra-rest/remaining.json"), 4)]

    parents = {n: row["source_sha256"] for n, row in lower["modules"].items()}
    require(len(parents) == 104, "Unexpected foundation module count")
    base_inputs = {"CoreTraceAndFleet": parents["CoreTraceAndFleet"],
                   "PackedUnitCases": lower["source_sha256"]}
    for module, digest in base_inputs.items():
        name = module + ".lean"
        (out / name).write_bytes(material(f"{BASE}/packed-unit-cases/{name}", digest, ORIGINAL))
    for name, digest in {"split.py": "4a51c547606e27249d7461c2e306eb590341f3f9eff6d60b6595d9b50d935f53",
                         "replay-split.py": "7c9109b7af6e8179d0dd146191ead6ae6829257c22d6fd241f01155ba9d6d36a"}.items():
        (out / name).write_bytes(material(f"{FIRST}/{name}", digest))
    run([sys.executable, "split.py"])
    runpy.run_path("replay-split.py")["close_module"]()
    decision = "0d876833fff965e47c5ccad597d52d0a10b8c278dbe05a1956f408a1acea7cb5"
    (out / "PackedDecision.lean").write_bytes(material("lemmas/PackedDecision.lean", decision))

    if supplied is None:
        packet = material(f"{PARTITION}/e107-decision-replay.tar.gz", "3fd3071c707966030d9cb514913d65473b8b2cd2a176036104d9791e808ca57b")
        destination = out / "decision-input"
        with tarfile.open(fileobj=io.BytesIO(packet), mode="r:gz") as tar:
            tar.extractall(destination, filter="data")
        scripts = list(destination.rglob("rebuild.py"))
        require(len(scripts) == 1, "Missing unique decision packet rebuilder")
        run([sys.executable, scripts[0], repo, out / "regenerated"], cwd=scripts[0].parent)
        supplied = out / "regenerated/Hybrid-optimized.lean"
    checked(supplied.read_bytes(), CANDIDATE, str(supplied))
    full = material(f"{EXTRA}/all-pivots.json", "f8ce25518c3dc2fad8943304590f41d20b9c78c7fad44ab4a2961c01b5454fe1")
    (out / "all-pivots.json").write_bytes(full)

    # The frozen generator emits all sources before its first compiler operation.
    # Invoke that original emission code. The independent checks run below.
    boundary = b'    result={"started_utc":'
    require(generator.count(boundary) == 1, "Unrecognized split generator")
    header = generator.split(boundary)[0]
    (out / "emit-splits.py").write_bytes(header + b'\nif __name__ == "__main__":\n    main()\n')
    all_rows = {r["caseIndex"]: r for r in json.loads(full)["rows"]}
    partition, names = [], []
    for file, raw, size in packets:
        rows = json.loads(raw)["rows"]
        indices = [row["caseIndex"] for row in rows]
        require(len(rows) == (22 if size == 1 else 20), f"Wrong group size for {file}")
        require(all(all_rows[i] == row for i, row in zip(indices, rows)), f"Changed original row in {file}")
        partition.extend(indices)
        (out / file).write_bytes(raw)
        run([sys.executable, "emit-splits.py", file, supplied, "--group-size", str(size)])
        require((out / "PackedCaseWords.lean").read_bytes() == word_source, "registeredWords bytes differ")
        if size == 1:
            names.extend(f"DecisionCase{i:03}" for i in indices)
        else:
            names.extend(f"DecisionBatch{offset:03}" for offset in range(0, len(rows), size))
    require(len(partition) == len(set(partition)) == len(all_rows) == 42 and set(partition) == all_rows.keys(), "Incorrect case partition")
    module_refs = proof["additional_42"]["per_module"]
    require(len(names) == 27 and set(names) == module_refs.keys(), "Wrong recorded module set")
    run([sys.executable, "assemble-143.py", "all-pivots.json", "--modules", *names])
    expected = dict(parents)
    expected.update({"PackedDecision": decision, "PackedCaseWords": hashlib.sha256(word_source).hexdigest()})
    expected.update({n: record["source_sha256"] for n, record in module_refs.items()})
    for name in ("CertifiedWords", "All143"):
        record = proof["sources"][f"all143/{name}.lean"]
        require((out / (name + ".lean")).read_bytes() == record["utf8"].encode(), f"Original {name} bytes differ")
        expected[name] = record["sha256"]
    require(expected["All143"] == AGGREGATE and len(expected) == 135, "Final receipt identity differs")
    for module, digest in expected.items():
        checked((out / (module + ".lean")).read_bytes(), digest, module)
    print(f"Verified all {len(expected)} original module sources. All143.lean SHA-256 {AGGREGATE}", flush=True)
    if args.sources_only:
        return

    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.33.1," in version and LEAN_REV in version, "Expected stock Lean 4.33.1")
    os.environ.update(LEAN_PATH=str(out), LEAN_NUM_THREADS="1")
    order = ["CoreTraceAndFleet", "PackedDefinitions", *[f"PackedWitness{i:03}" for i in range(101)],
             "PackedAll", "PackedDecision", "PackedCaseWords", *names, "CertifiedWords", "All143"]
    require(len(order) == len(set(order)) == len(expected) and set(order) == expected.keys(), "Incomplete verification order")
    for module in order:
        run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"])
        run(["leanchecker", "-v", module])
    print(f"Strict compiler and standalone kernel passed all {len(order)} modules.")

if __name__ == "__main__":
    main()
