"""Check every original full-set and pivot on the registered cycle-481 path."""
import hashlib
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess

from check_ray_policy_shards import verify

WORKER = Path(os.environ["GITHUB_WORKSPACE"]) / "control/research/math-fleet/workers/w113"
HERE = WORKER / "notes/vega-uniform"
OUT = Path(os.environ["GITHUB_WORKSPACE"]) / "policy-verdict"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    request = json.loads((HERE / "original-policy-request.json").read_bytes())
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("pinned Lean executable missing")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    assert request["compiler_revision"] in version and "version 4.33.1," in version
    base, generated = OUT / "foundation", OUT / "shards"
    base.mkdir(parents=True)
    generated.mkdir()
    for path, expected in request["source_sha256"].items():
        assert digest((WORKER / path).read_bytes()) == expected, path
    for name, item in request["foundation"].items():
        record = json.loads((WORKER / item["receipt"]).read_bytes())
        raw = lzma.decompress((WORKER / item["archive"]).read_bytes())
        src = (WORKER / item["source"]).read_bytes()
        assert digest(src) == record["source_sha256"] == item["source_sha256"]
        assert digest(raw) == record["object_sha256"] == item["object_sha256"]
        assert record.get("native_exit", record.get("exit_code")) == 0
        (base / (name + ".olean")).write_bytes(raw)
        (base / (name + ".lean")).write_bytes(src)
    program = HERE / "cycle-envelope/original-ray/verify_insert_transitions.mjs"
    observed = subprocess.check_output(["node", str(program)])
    assert observed == program.with_name("insert-transitions.json").read_bytes()
    (OUT / "insert-transitions.json").write_bytes(observed)
    verify(lean, generated, base, list(range(13)), 2, 4, 16)
    name = "RayAllOriginalPolicies"
    source = HERE / (name + ".lean")
    shutil.copyfile(source, generated / source.name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(generated), str(base)]))
    cmd = [lean, "-j1", "-DautoImplicit=false", "-o", name + ".olean", source.name]
    log = generated / (name + ".log")
    with log.open("wb") as stream:
        subprocess.run(cmd, cwd=generated, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
    transcript = log.read_text()
    decl = "VegaRayPolicies.all_original_policy_checks"
    axioms = {}
    for theorem in ("VegaRayPolicies.all_pivots", decl):
        if f"'{theorem}' does not depend on any axioms" in transcript:
            used = []
        else:
            checked = re.search(re.escape(theorem) + r"'? depends on axioms:\s*\[([^\]]*)\]", transcript, re.S)
            assert checked, theorem
            used = [a.strip() for a in checked[1].split(",") if a.strip()]
        assert set(used) <= {"propext", "Quot.sound", "Classical.choice"}
        axioms[theorem] = used
    assert "sorryAx" not in transcript and "error:" not in transcript
    outputs = [json.loads((generated / ("RayP%02d-accepted.json" % p)).read_bytes()) for p in range(13)]
    assert all(r["pivot"] == p and r["native_exit"] == 0 and r["certified_policy_count"] == 4096
               for p, r in enumerate(outputs))
    result = {"theorem": decl, "compiler": version, "command": cmd, "native_exit": 0,
              "source_sha256": digest(source.read_bytes()), "object_sha256": digest((generated / (name + ".olean")).read_bytes()),
              "log_sha256": digest(log.read_bytes()), "axioms": axioms, "pivots": 13, "distinct_policies": 53248,
              "scope": "primitive interval and quadratic controls for every full-set/pivot on mask 481",
              "certificate": os.environ["GITHUB_SHA"]}
    (OUT / "accepted-original-policies.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
