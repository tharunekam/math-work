"""Run the pinned official checker on the Erdős 132 pencil reduction child."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

UPSTREAM = "eaa7d9e2bb27066f8f2a5a5493a2b67039912812"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TARGET = "erdos-132.R3.H2.R1.H3"
MODULE = "OMAReductions.R_erdos_132_R3_H2_R1"
PROOF = "proofs/" + TARGET + ".lean"
PREREQUISITES = ["statements/erdos-132.lean", "reductions/erdos-132.R3.lean",
                 "reductions/erdos-132.R3.H2.R1.lean"]
REQUIRED_TOOLS = ["tools/check.sh", "tools/lint.py", "tools/oma_audit.lean",
                  "tools/oma_stage.lean", "tools/proof_checkout.py"]

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def tracked(repo, rev, path):
    return git(repo, "show", rev + ":" + path)

def write(record, path):
    path.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path, nargs="?")
    parser.add_argument("--upstream", required=True, type=Path)
    parser.add_argument("--formal", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--mode", choices=("prepare", "lint", "check"), default="check")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    repo = args.upstream.resolve()
    checker = out / "official"
    checker.mkdir(exist_ok=True)
    source_hashes = {}
    for name in ["data/catalog.json", "data/extra.json", *REQUIRED_TOOLS, *PREREQUISITES]:
        data = tracked(repo, UPSTREAM, name)
        dest = checker / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        if dest.suffix == ".sh":
            dest.chmod(0o755)
        source_hashes[name] = digest(data)
    pinned = json.loads((checker / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"]
    if pinned != FORMAL:
        raise ValueError("unexpected formal-conjectures commit " + pinned)
    source = {"upstream_commit": UPSTREAM, "formal_conjectures_commit": FORMAL,
              "required_import": MODULE, "proof_path": PROOF, "immutable_inputs": source_hashes}
    write(source, out / "source.json")
    if args.mode == "prepare":
        print("Original checker, catalogue, statement and both reduction files restored.", flush=True)
        return
    if args.submission is None:
        parser.error("supply the exact candidate file")
    dest = checker / PROOF
    dest.parent.mkdir(exist_ok=True)
    dest.write_bytes(args.submission.resolve().read_bytes())
    source["submission_sha256"] = digest(dest.read_bytes())
    write(source, out / "source.json")
    lint_cmd = ["python3", "-I", "tools/lint.py", PROOF, "data/catalog.json"]
    with (out / "lint.json").open("wb") as out_file:
        lint = subprocess.run(lint_cmd, cwd=checker, stdout=out_file)
    print((out / "lint.json").read_text(), flush=True)
    lint.check_returncode()
    lint_result = json.loads((out / "lint.json").read_bytes())
    if lint_result["imports"] != MODULE or lint_result["theorem"] != "OMA.solution":
        raise ValueError(("unexpected lint target", lint_result))
    if args.mode == "lint":
        return
    if args.formal is None:
        parser.error("--formal must point to a private, cache-equipped formal-conjectures checkout")
    fc = args.formal.resolve()
    if git(fc, "rev-parse", "HEAD").decode().strip() != FORMAL:
        raise ValueError("wrong formal-conjectures checkout")
    if (fc / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise ValueError("wrong Lean project toolchain")
    version = subprocess.check_output(["lean", "--version"], cwd=fc, text=True).strip()
    if LEAN not in version:
        raise ValueError("wrong Lean executable: " + version)
    env = dict(os.environ, OMA_FC=str(fc))
    # This standalone checker directory contains just the exact, complete imported files.
    # Let the upstream library stager resolve them on disk, independent of other Git state.
    env.pop("OMA_CHECK_GIT_SOURCE", None)
    env.pop("OMA_FC_TEMPLATE", None)
    env.pop("OMA_FC_SHARED_SOURCES", None)
    cmd = ["bash", "tools/check.sh", PROOF, str(out / "verdict.json")]
    (out / "verdict.json").unlink(missing_ok=True)
    audit = {"command": cmd, "cwd": str(checker), "OMA_FC": str(fc), "lean_version": version,
             "submission_sha256": source["submission_sha256"], "start_unix": time.time()}
    write(audit, out / "kernel.json")
    with (out / "check.log").open("wb") as log:
        proc = subprocess.Popen(cmd, cwd=checker, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        assert proc.stdout is not None
        for line in proc.stdout:
            log.write(line)
            log.flush()
            print(line.decode(errors="replace"), end="", flush=True)
        rc = proc.wait()
    audit.update(exit_code=rc, finish_unix=time.time())
    if (out / "verdict.json").exists():
        verdict = json.loads((out / "verdict.json").read_bytes())
        audit["verdict"] = verdict
        print(json.dumps(verdict, ensure_ascii=False), flush=True)
    write(audit, out / "kernel.json")
    if rc or audit.get("verdict", {}).get("verdict") != "accepted":
        raise SystemExit(rc or 1)
    if digest(dest.read_bytes()) != source["submission_sha256"]:
        raise RuntimeError("submission bytes changed during official check")

if __name__ == "__main__":
    main()
