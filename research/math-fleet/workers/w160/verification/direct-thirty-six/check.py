"""Generate only the 36 new W160 direct simplex proofs and audit one balanced group."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path.cwd()
CONTROL = Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence"
SOURCE = EVIDENCE / "research/math-fleet/workers/w160/vega16"
TEN = SOURCE / "ten"
RESULT = ROOT / "result"
OUTPUT = RESULT / "sources"
FORMAL = ROOT / "formal"
PINS = json.loads((CONTROL / "bindings.json").read_text())
EVENT_SHA = os.environ["GITHUB_SHA"]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def write(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify(path, digest, blob, size):
    data = path.read_bytes()
    git = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if len(data) != size or sha(data) != digest or git != blob:
        raise ValueError(f"immutable source mismatch at {path}")


def git_head(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()


def prepare(group):
    OUTPUT.mkdir(exist_ok=True, parents=True)
    if git_head(EVIDENCE) != PINS["evidence_commit"] or git_head(CONTROL) != EVENT_SHA:
        raise ValueError("event or immutable source checkout mismatch")
    if git_head(ROOT / "runtime") != PINS["runtime_action_commit"]:
        raise ValueError("runtime action revision mismatch")
    for name, p in PINS["modules"].items():
        verify(SOURCE / name, p["sha256"], p["git_blob"], p["bytes"])
    previous_file = TEN / "coverage-897.json"
    prior = previous_file.read_bytes()
    prior_oid = hashlib.sha1(b"blob " + str(len(prior)).encode() + b"\0" + prior).hexdigest()
    if prior_oid != PINS["prior_atomic_coverage"]:
        raise ValueError("published prior coverage changed")
    previous = json.loads(prior)["completed_ids"]
    rows = {int(key): row for key, row in PINS["roots"].items()}
    groups = PINS["batches"]
    flat = [i for part in groups for i in part]
    if len(set(previous)) != 897 or len(flat) != len(set(flat)) or set(flat) != set(rows):
        raise ValueError("invalid prior native catalogue or batch partition")
    if len(rows) != 36 or set(previous).intersection(rows):
        raise ValueError("direct roots overlap previous native acceptances")
    receipts = {row["root"]: row for row in json.loads((TEN / "symmetry-947/new-donors.json").read_text())}
    if set(receipts) != set(rows):
        raise ValueError("new-donor list does not match the selected 36 roots")
    records = {}
    for root in groups[group]:
        row = rows[root]
        path = TEN / "hosted-regions" / f"root-{root}.json"
        receipt = path.with_name(f"root-{root}-receipt.json")
        verify(path, row["packet_sha256"], row["packet_git_blob"], row["packet_bytes"])
        verify(receipt, row["receipt_sha256"], row["receipt_git_blob"], row["receipt_bytes"])
        info = json.loads(receipt.read_text())
        if (info["root"] != root or info["complete"] is not True or info["unresolved_leaves"] != 0
                or info["checked_leaves"] != row["leaves"] or info["paired_integer_checks"] != row["paired_integer_checks"]
                or info["sha256"] != row["packet_sha256"] or receipts[root]["git_blob"] != row["receipt_git_blob"]):
            raise ValueError(f"incomplete or differently bound integer certificate for root {root}")
        destination = OUTPUT / f"Root{root}.lean"
        command = ["node", str(TEN / "lean/emit.cjs"), str(path), str(root), str(destination)]
        emitted = json.loads(subprocess.check_output(command, text=True))
        if emitted != ({k: row[k] for k in ("halves", "leaves", "internal")} | {"simplex": root}):
            raise ValueError(f"emitter metadata mismatch for root {root}")
        verify(destination, row["sha256"], row["git_blob"], row["bytes"])
        records[root] = {"command": command, "counts": emitted, "native_source": row}
    write(RESULT / "emission.json", {
        "evidence_commit": PINS["evidence_commit"], "workflow_event_commit": EVENT_SHA,
        "batch": group, "roots": records, "runtime_action_commit": PINS["runtime_action_commit"],
        "runtime_artifact": PINS["runtime_artifact"]})
    shutil.copyfile(CONTROL / "bindings.json", RESULT / "bindings.json")
    return {f"Root{i}": OUTPUT / f"Root{i}.lean" for i in groups[group]}


def fresh_import(modules, group):
    receipt = json.loads((RESULT / "check.json").read_text())
    if PINS["compiler_commit"] not in receipt["lean"] or receipt["worker_commit"] != PINS["evidence_commit"]:
        raise ValueError("native compiler or evidence revision mismatch")
    if set(receipt["modules"]) != set(modules) | {"Interpolation", "Midpoint", "TenPacket", "TenMeaning", "TenCover"}:
        raise ValueError("incomplete native module set")
    targets = {}
    lines = []
    for name in modules:
        target = "W160Ten" + name + ".sparse_root"
        rec = receipt["modules"][name]
        if rec["exit"] != 0 or rec["source_sha256"] != PINS["roots"][name[4:]]["sha256"]:
            raise ValueError(f"wrong native input or return code for {name}")
        if rec["checker_input_sha256"] != sha((FORMAL / (name + ".lean")).read_bytes()):
            raise ValueError(f"wrong elaborated source for {name}")
        if rec["object_sha256"] != sha((FORMAL / (name + ".olean")).read_bytes()):
            raise ValueError(f"compiled module changed at {name}")
        if target not in rec["axioms"] or not set(rec["axioms"][target]) <= STANDARD:
            raise ValueError(f"missing or unexpected axiom report for {name}")
        lines.append("import " + name)
        targets[target] = sorted(rec["axioms"][target])
    for target in targets:
        lines.extend(["#check " + target, "#print axioms " + target])
    path = FORMAL / "FreshDirectRoots.lean"
    path.write_text("\n".join(lines) + "\n")
    shutil.copyfile(path, RESULT / path.name)
    variables = json.loads((ROOT / "support/runtime.json").read_text())["vars"]
    env = os.environ.copy()
    for key, value in variables.items():
        env[key] = value.replace("@WORK@", str(ROOT)).replace("@TEMP@", os.environ["RUNNER_TEMP"])
    cmd = ["lean", "-j1", path.name]
    proc = subprocess.run(cmd, cwd=FORMAL, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (RESULT / "fresh.log").write_bytes(proc.stdout)
    stdout = proc.stdout.decode()
    print(stdout, flush=True)
    if proc.returncode or any(token in stdout for token in ["sorryAx", "declaration uses 'sorry'", "error:"]):
        raise ValueError("fresh reimport failed")
    for name, axes in targets.items():
        pattern = re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^\]]*)\]"
        hit = re.search(pattern, stdout)
        if hit:
            actual = sorted(v.strip() for v in hit.group(1).split(",") if v.strip())
        elif "'" + name + "' does not depend on any axioms" in stdout:
            actual = []
        else:
            raise ValueError("missing fresh axiom audit for " + name)
        if actual != axes:
            raise ValueError("fresh axiom mismatch for " + name)
    write(RESULT / "verification.json", {
        "verification": "accepted", "batch": group, "event_commit": EVENT_SHA, "evidence_commit": PINS["evidence_commit"],
        "compiler": receipt["lean"], "command": cmd, "fresh_exit": proc.returncode,
        "fresh_stdout_sha256": sha(proc.stdout), "accepted": targets, "total": len(targets)})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("group", type=int, choices=range(2))
    args = parser.parse_args()
    modules = prepare(args.group)
    sys.path.insert(0, str(TEN / "lean"))
    from kernel import main as check_native
    # The stock checker's worker_commit records the immutable evidence checkout.
    # The separately checked workflow event commit is retained by both surrounding receipts.
    os.environ["GITHUB_SHA"] = PINS["evidence_commit"]
    check_native(modules)
    fresh_import(modules, args.group)


if __name__ == "__main__":
    main()
