"""Check maximal support maps against their original incidence certificate and Lean theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path.cwd()
HERE = Path(__file__).resolve().parent
TEN = "research/math-fleet/workers/w160/vega16/ten/registered-supports-920/all-induced-homomorphisms"
MODULES = ROOT / "proof"
RESULT = ROOT / "result"
COARSE = (0x300, 0x1800, 0x4200, 0x9000)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = ("W160MaximalSupport.preserves_edges", "W160MaximalSupport.mask_of_maximal_support")


def verify_inputs():
    path = ROOT / "maps" / TEN / "certificate.json"
    data = path.read_bytes()
    cert = json.loads(data)
    pos = cert["positive"]
    masks = [item["mask"] for item in pos]
    assert len(masks) == len(set(masks)) == 119
    assert all(0 <= m < (1 << 16) for m in masks)
    assert all(m == n or m & n != m for m in masks for n in masks)
    target = {tuple(sorted(e)) for e in cert["targetEdges"]}
    edges = 0
    codes = []
    for row in pos:
        colors = row["colors"]
        assert len(colors) == 16 and all(type(v) == int and 0 <= v < 10 for v in colors)
        codes.append(sum(val << (4 * i) for i, val in enumerate(colors)))
        for i, j in cert["sourceEdges"]:
            if row["mask"] & (1 << i) and row["mask"] & (1 << j):
                assert tuple(sorted((colors[i], colors[j]))) in target
                edges += 1
    source = (HERE / "MaximalSupport.lean").read_text()
    for key, nums in (("masks", masks), ("images", codes)):
        pat = r"private def " + key + r" : Array ℕ := #\[([0-9, ]+)\]"
        got = re.findall(pat, source)
        assert len(got) == 1 and [int(v) for v in got[0].split(",")] == nums
    matches = [m for m in range(1 << 16) if any(m & top == m for top in masks)]
    def coarse(m):
        return bool(m & 255) and all(m & q for q in COARSE)
    result = dict(certificate_sha256=hashlib.sha256(data).hexdigest(), maxima=len(masks), checks=119 * 16 * 16,
                  induced_unordered_edges=edges, supports=len(matches), coarse=sum(map(coarse, range(1 << 16))),
                  coarse_covered=sum(map(coarse, matches)), by_size=[sum(m.bit_count() == k for m in matches) for k in range(17)])
    assert (result["induced_unordered_edges"], result["supports"], result["coarse"], result["coarse_covered"]) == (3191, 64725, 25500, 24733)
    return result


def main():
    finite = verify_inputs()
    if "--inputs-only" in __import__("sys").argv:
        print(json.dumps(finite, sort_keys=True))
        return
    assert json.loads((RESULT / "support-receipt.json").read_bytes())["finite_maps"] == 59
    runtime = json.loads((ROOT / "support/runtime.json").read_bytes())["vars"]
    env = {**os.environ, **runtime, "LEAN_PATH": str(MODULES) + os.pathsep + runtime["LEAN_PATH"]}
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT/"formal", env=env, text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    (MODULES/"MaximalSupport.lean").write_bytes((HERE/"MaximalSupport.lean").read_bytes())
    audit = "import MaximalSupport\n" + "".join("#check " + t + "\n#print axioms " + t + "\n" for t in TARGETS)
    (MODULES/"FreshMaximalMaps.lean").write_text(audit)
    records = {}
    for name in ("MaximalSupport", "FreshMaximalMaps"):
        src = MODULES / (name + ".lean")
        obj = MODULES / (name + ".olean")
        cmd = ["lean", "-j1", "--root=" + str(MODULES), "-o", str(obj), str(src)]
        job = subprocess.run(cmd, cwd=ROOT/"formal", env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=2700)
        (RESULT/(name+".log")).write_bytes(job.stdout)
        print(name, job.returncode, job.stdout.decode(errors="replace"), flush=True)
        job.check_returncode()
        assert b"sorryAx" not in job.stdout and b"declaration uses 'sorry'" not in job.stdout
        records[name] = dict(command=cmd, exit=job.returncode, source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
                             olean_sha256=hashlib.sha256(obj.read_bytes()).hexdigest(), stdout=job.stdout.decode())
    raw = records["FreshMaximalMaps"]["stdout"]
    axioms = {}
    for target in TARGETS:
        m = re.search(re.escape("'" + target + "' depends on axioms:") + r"\s*\[([^\]]+)\]", raw)
        assert m, target
        allowed = {v.strip() for v in m[1].split(",")}
        assert allowed <= ALLOWED
        axioms[target] = sorted(allowed)
    result = dict(commit=os.environ["GITHUB_SHA"], toolchain=version, original_aggregate_prerequisite="ten-class Target",
                  checked_declarations=axioms, finite=finite, commands=records)
    (RESULT/"maximal-support.json").write_text(json.dumps(result, indent=2)+"\n")


if __name__ == "__main__":
    main()
