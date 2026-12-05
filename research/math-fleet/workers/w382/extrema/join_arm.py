"""Match immutable workflow evidence and check every cube in the final assembly."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ORIGINAL = "64ab02bfa9308b68b616db74cd90cd4e3d525ca5"
PRIOR = "ea256c557a19175ef7970286c71faa34f7479641"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def verify_cubes(build, metadata):
    expected = json.loads((HERE / "all96-kernel-receipt.json").read_text())
    actual = {a["name"]: a for a in json.loads(metadata.read_text())["artifacts"]}
    assert expected["source_commit"] == ORIGINAL and expected["prior"] == PRIOR
    base = actual["exact-extrema-base"]
    assert base["id"] == 15940879769 and base["digest"] == "sha256:3a0c40746287a6ce032deaa1ea8e3a29150716ff4bf378304e314fc36b2541ae"
    for item in actual.values():
        assert item["workflow_run"]["head_sha"] == ORIGINAL and not item["expired"]
    cubes = []
    leaves = 0
    for lane, record in enumerate(expected["groups"]):
        assert lane == record["lane"]
        artifact = actual[f"exact-extrema-group-{lane}"]
        assert (artifact["id"], artifact["digest"]) == (record["artifact"], record["zip_sha256"])
        observed = json.loads((build / f"group{lane:02d}.receipt.json").read_text())
        assert observed == json.loads(record["stdout"])
        assert observed["source_commit"] == ORIGINAL and observed["prior_commit"] == PRIOR
        for cube, count in record["per_cube_leaves"]:
            assert cube in observed["cubes"] and (build / f"ExactCube{cube:02d}.olean").stat().st_size
            assert set(observed["axioms"][f"FourTermInterval.AffineCover.DigitCover.ExactCube{cube:02d}.finished"]) <= ALLOWED
            cubes.append(cube)
            leaves += count
    assert sorted(cubes) == list(range(96)) and leaves == 39693
    print(f"Matched all {len(cubes)} checked cubes and {leaves} leaves.", flush=True)


def canonical(build, prior):
    sources = {"IntervalBridge": HERE / "CanonicalBridge.lean", "CountTransfer": prior / "CountTransfer.lean",
               "SharpWitness90": prior / "SharpWitness90.lean", "SharpWitness90Finset": prior / "SharpWitness90Finset.lean",
               "Bounds90Finset": HERE / "Bounds90Finset.lean"}
    keys = {"CountTransfer": "2fdd2d3e8bded76cdfc78b65367f4ca7e68cbfb9",
            "SharpWitness90": "f110a93cb3f9a6164939c5f79bfbc6b514493079",
            "SharpWitness90Finset": "53e1323c3460c173e070284743c98ca2443a26dd"}
    paths = [str(build)] + [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(paths)}
    commands = []
    def run(args):
        commands.append(args)
        print("+", " ".join(args), flush=True)
        proc = subprocess.run(args, cwd=build, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        return proc.stdout

    version = run(["lean", "--version"]).strip()
    assert COMPILER in version and "4.33.1" in version
    for module, src in sources.items():
        data = src.read_bytes()
        if module in keys:
            assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\x00" + data).hexdigest() == keys[module]
        assert not re.search(rb"\b(sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*axiom\s", data, re.M)
        shutil.copyfile(src, build / (module + ".lean"))
        result = run(["lean", "-DwarningAsError=true", "-j1", "-o", module + ".olean", module + ".lean"])
        assert not re.search(r"\b(?:error|warning):", result)
        assert (build / (module + ".olean")).stat().st_size > 0
    names = ["FourAP90.no_terms", "FourAP90.intervalBound_of_count", "FourAP90.sharp_example",
             "Erdos142Interval90.upper90_le46", "Erdos142Interval90.finset_le46", "Erdos142Interval90.bounds90"]
    (build / "CanonicalAudit.lean").write_text("import Bounds90Finset\n" + "".join("#print axioms " + n + "\n" for n in names))
    raw = run(["lean", "--json", "CanonicalAudit.lean"])
    (build / "CanonicalAudit.jsonl").write_text(raw)
    audit = {}
    for line in raw.splitlines():
        msg = json.loads(line)
        assert msg["severity"] == "information"
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", msg["data"].strip())
        assert m and m[1] not in audit
        audit[m[1]] = sorted(x.strip() for x in (m[2] or "").split(",") if x.strip())
        assert set(audit[m[1]]) <= ALLOWED
    assert set(audit) == set(names)
    output = dict(source=os.environ["GITHUB_SHA"], prior=PRIOR, cubes=ORIGINAL, lean=version,
                  commands=commands, axioms=audit, lower=40, upper=46, exit_status=0)
    (build / "canonical.receipt.json").write_text(json.dumps(output, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("phase", choices=["cubes", "canonical"])
    p.add_argument("build", type=Path)
    p.add_argument("input", type=Path)
    args = p.parse_args()
    if args.phase == "cubes":
        verify_cubes(args.build.resolve(), args.input)
    else:
        canonical(args.build.resolve(), args.input.resolve())
