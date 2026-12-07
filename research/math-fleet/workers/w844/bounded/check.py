"""Check the exact W844 middle certificate with the canonical batch sandbox."""
from datetime import datetime, timezone
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT_ID = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4"
FIRST = ROOT_ID + ".R1"
selection = os.environ["MODE"].split("-R1", 1)[0].removeprefix("exact-middle-").split("-H")
ENDPOINT = int(selection[0])
PART = int(selection[1]) if len(selection) == 2 else None
if PART is not None and (ENDPOINT, PART) not in {(3, 1), (4, 1), (4, 2)}:
    raise ValueError("unknown bounded interval")
if ENDPOINT not in (3, 4):
    raise ValueError("unknown bounded check mode")
SECOND = FIRST + f".H{ENDPOINT}.R1"
SOURCE_ROOT = "research/math-fleet/workers/w844"
EXPECTED_BLOBS = {
    "reductions/" + FIRST + ".lean": "1f55277f63deb7338ca87b396d3861d9edc8fc45",
    "reductions/" + SECOND + ".lean": {
        3: "188f65983b96db3613317e80dfa6f26ff10e2e20",
        4: "58259404c898148cc8ff9c4b7ca1b8c72705f553",
    }[ENDPOINT],
    "proofs/" + SECOND + ".H3.lean": {
        3: "04960a59950879b9def07453b51a4d02d9beaee2",
        4: "4a4c110af0a01f667965ae6282a950bb2f5c53e2",
    }[ENDPOINT],
}
PROOF_FOLDER = "components-partitioned"
if PART is not None:
    interval, proof = {
        (3, 1): ("9783c7f920508377af265119ab185438868ffa79", "54ea07e2545f8ebc9077897b7e20d2e944647327"),
        (4, 1): ("dd91ffe3e8c7310ffdad032d5ad957592ac75e78", "faa6c989d912c6189da003739d07c355103c8017"),
        (4, 2): ("dd91ffe3e8c7310ffdad032d5ad957592ac75e78", "94e053771925b0e0a451c297a9dfc8d58640070f"),
    }[(ENDPOINT, PART)]
    if (ENDPOINT, PART) == (3, 1) and os.environ.get("W844_SERIAL_CHECKPOINTS") == "1":
        proof = "94acc7f9979fe93622672aa6cabc4aa1afc5e7b7"
        PROOF_FOLDER = "bounded/serial"
    if (ENDPOINT, PART) == (4, 1) and os.environ.get("W844_SERIAL_CHECKPOINTS") == "1":
        proof = "201af1593f049dcf51fe69fd87f87854ac555b3d"
        PROOF_FOLDER = "bounded/serial"
    if (ENDPOINT, PART) == (4, 2) and os.environ.get("W844_STRUCTURAL_ORDER") == "1":
        proof = "5a9be4a7338949634fa91086d1d41900663af7eb"
        PROOF_FOLDER = "bounded/structural"
    if ENDPOINT == 4 and os.environ.get("W844_INDIVIDUAL_BLOCKS") == "1":
        proof = {1: "e59536c7d5a98aa118e6f3c8ba19321cc9198838", 2: "52a995c12676b8720962df01a3b0f78fb148f41e"}[PART]
        PROOF_FOLDER = "bounded/atomic-blocks"
    if ENDPOINT == 4 and PART in (1, 2) and os.environ.get("W844_FIXED_PLANES") == "1":
        proof = {1: "706e9cb9caff1935aae468e0b47f10d5cfe545c3",
                 2: "c280371b448e49087545dca5264ad6b0fa29a196"}[PART]
        PROOF_FOLDER = "alternative/middle-slices/fixed-planes"
    if (ENDPOINT, PART) == (4, 1) and os.environ.get("W844_SCALAR_GROUPS") == "1":
        proof = "e8aee191a539ceccaf43fb2a6371f2cb60f61d55"
        PROOF_FOLDER = "bounded/joined-window-partition/numeric-core/scalar-bounded"
    EXPECTED_BLOBS["reductions/" + SECOND + ".H3.R1.lean"] = interval
    EXPECTED_BLOBS["proofs/" + SECOND + f".H3.R1.H{PART}.lean"] = proof


# Optional exact first-window subdivision. The reduction and each positive file
# occupy their own one-file candidate and official sandbox.
subdivision_value = os.environ.get("W844_FIRST_WINDOW_PIECE")
SUBDIVISION = int(subdivision_value) if subdivision_value else None
if SUBDIVISION is not None:
    if (ENDPOINT, PART) != (4, 1) or not 0 <= SUBDIVISION <= 4:
        raise ValueError("unrecognized first-window subdivision")
    SPLIT_ROOT = SECOND + ".H3.R1.H1.R1"
    SPLIT_FOLDER = "bounded/joined-window-partition"
    EXPECTED_BLOBS.update({
        "reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.lean": "e794dde01d73153569a830e785fd8c721f2929c2",
        "proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H1.lean": "77fdd5d1879f19ad58b202186d4ff387fa359f0a",
        "proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2.lean": "38468f4d9286e157265eaff3e29479a15d48a045",
        "proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H3.lean": "6cac5dbc0b6202b406f66f48c442b1249d998cd0",
        "proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4.lean": "7d2af707cca27474947d5fa03ff527947bda1153",
    })


def git(repo, *args):
    return subprocess.run(
        ["git", *args], cwd=repo, check=True, capture_output=True, text=True
    ).stdout.strip()


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def selected_sources(workspace):
    work = workspace / "work"
    prerequisites = [
        (work, "", "reductions/" + FIRST + ".lean"),
        (work, "components-3" if ENDPOINT == 3 else "components",
         "reductions/" + SECOND + ".lean"),
    ]
    if SUBDIVISION is not None:
        prerequisites += [
            (work, "components-partitioned", "reductions/" + SECOND + ".H3.R1.lean"),
            (work, SPLIT_FOLDER, "reductions/" + SPLIT_ROOT + ".lean"),
        ]
        if SUBDIVISION:
            prerequisites += [(work, SPLIT_FOLDER,
                               "proofs/" + SPLIT_ROOT + ".H" + str(SUBDIVISION) + ".lean")]
        return prerequisites
    if PART is None:
        return prerequisites + [(work, "components-exact", "proofs/" + SECOND + ".H3.lean")]
    return prerequisites + [
        (work, "components-partitioned", "reductions/" + SECOND + ".H3.R1.lean"),
        (work, PROOF_FOLDER, "proofs/" + SECOND + f".H3.R1.H{PART}.lean"),
    ]


def stage(workspace):
    mode = os.environ["MODE"]
    canonical = workspace / "canonical"
    results = workspace / "results"
    results.mkdir(exist_ok=True)
    if git(canonical, "rev-parse", "HEAD") != os.environ["BASE"]:
        raise ValueError("canonical base mismatch")
    if git(workspace / "formal", "rev-parse", "HEAD") != os.environ["FCPIN"]:
        raise ValueError("Formal Conjectures revision mismatch")
    catalog = json.loads((canonical / "data/catalog.json").read_text())
    if catalog["meta"]["upstreamCommit"] != os.environ["FCPIN"]:
        raise ValueError("canonical catalog pin mismatch")
    ancestors = []
    for path in sorted((canonical / "reductions").glob("*.lean")):
        name = path.relative_to(canonical).as_posix()
        blob = git(canonical, "hash-object", str(path))
        if blob != git(canonical, "rev-parse", "HEAD:" + name):
            raise ValueError("altered canonical prerequisite")
        ancestors.append({"path": name, "git_blob": blob})
    if len(ancestors) != 3:
        raise ValueError("wrong canonical prerequisite inventory")
    write_json(results / "ancestor-blobs.json", ancestors)
    scripts = {}
    for name in ("batch_check.sh", "check.sh", "lint.py", "proof_checkout.py"):
        path = "tools/" + name
        scripts[path] = git(canonical, "rev-parse", "HEAD:" + path)
    write_json(results / "checker-blobs.json", scripts)
    (canonical / "statements").mkdir(exist_ok=True)
    git(canonical, "config", "user.name", "math-fleet Lean checker")
    git(canonical, "config", "user.email", "github-actions[bot]@users.noreply.github.com")
    inventory = []
    for repo, folder, name in selected_sources(workspace):
        source_path = (Path(SOURCE_ROOT) / folder / name).as_posix()
        data = (repo / source_path).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        revision = git(repo, "rev-parse", "HEAD")
        if len(data) > 524288:
            raise ValueError("oversized candidate")
        if blob != EXPECTED_BLOBS[name]:
            raise ValueError("the exact verified prerequisite or candidate bytes differ")
        git(canonical, "sparse-checkout", "add", "/" + name)
        destination = canonical / name
        if destination.exists():
            raise ValueError("candidate already present before staging")
        destination.parent.mkdir(exist_ok=True)
        destination.write_bytes(data)
        parent = git(canonical, "rev-parse", "HEAD")
        lint = subprocess.run(
            ["python3", "-I", "tools/lint.py", name, "data/catalog.json"],
            cwd=canonical, capture_output=True, text=True
        )
        (results / ("lint-" + destination.name + ".json")).write_text(lint.stdout)
        (results / ("lint-" + destination.name + ".stderr.txt")).write_text(lint.stderr)
        if lint.returncode:
            raise RuntimeError("canonical lint failed for " + name + "\n" + lint.stdout)
        git(canonical, "add", "--sparse", "--", name)
        git(canonical, "diff", "--cached", "--check")
        if git(canonical, "diff", "--cached", "--name-only").splitlines() != [name]:
            raise ValueError("unexpected candidate diff")
        git(canonical, "commit", "-qm", "Check the exact W844 " + mode + " candidate")
        revision_candidate = git(canonical, "rev-parse", "HEAD")
        (results / ("chain-" + str(len(inventory) + 1) + ".commit")).write_text(
            git(canonical, "cat-file", "commit", revision_candidate) + "\n"
        )
        inventory.append({
            "path": name, "git_blob": blob, "sha256": digest, "bytes": len(data),
            "source_repository": "tharunekam/math-work", "source_commit": revision,
            "source_path": source_path, "candidate_parent": parent,
            "candidate_commit": revision_candidate,
        })
    target = inventory[-1]
    (results / "candidate.commit").write_text(
        git(canonical, "cat-file", "commit", target["candidate_commit"]) + "\n"
    )
    (results / "candidate-parent.commit").write_text(
        git(canonical, "cat-file", "commit", target["candidate_parent"]) + "\n"
    )
    final_diff = git(canonical, "diff", "--name-status",
                     target["candidate_parent"], target["candidate_commit"])
    if final_diff != "A\t" + target["path"]:
        raise ValueError("the target commit is not an exact single added file")
    (results / "candidate-diff.txt").write_text(final_diff + "\n")
    git(canonical, "checkout", "--quiet", "--detach", target["candidate_parent"])
    if (canonical / target["path"]).exists():
        raise ValueError("target must be absent from the checked parent")
    if git(canonical, "status", "--porcelain"):
        raise ValueError("canonical parent has an unexpected worktree change")
    write_json(results / "source-blobs.json", inventory)
    write_json(results / "prepared.json", {
        "mode": mode, "canonical_base": os.environ["BASE"],
        "worker_commit": os.environ["GITHUB_SHA"],
        "target": target["path"], "candidate_commit": target["candidate_commit"],
        "candidate_parent": target["candidate_parent"],
        "candidate_tree": git(canonical, "rev-parse", target["candidate_commit"] + "^{tree}"),
        "parent_tree": git(canonical, "rev-parse", target["candidate_parent"] + "^{tree}"),
        "private_prerequisites": inventory[:-1],
        "context_label": "w844-private-" + mode,
        "public_submission_created": False,
    })


def check(workspace):
    results = workspace / "results"
    prepared = json.loads((results / "prepared.json").read_text())
    canonical = workspace / "canonical"
    batch = workspace / "batch"
    work = batch / "target"
    if git(canonical, "rev-parse", "HEAD") != prepared["candidate_parent"]:
        raise ValueError("checker worktree is not the exact candidate parent")
    env = dict(os.environ, WS=str(canonical), BC=str(batch), OMA_FC=str(workspace / "formal"))
    shared_memory = env.setdefault("CHECK_MEM", "6G")
    solo = env.get("W844_SOLO_RETRY") == "1"
    if solo:
        env["CHECK_MEM"] = subprocess.check_output(
            ["bash", "-c", "source tools/batch_lib.sh && alone_mem"],
            cwd=canonical, env=env, text=True,
        ).strip()
        write_json(results / "solo-memory.json", {
            "shared": shared_memory, "alone": env["CHECK_MEM"],
            "configured_alone": env.get("CHECK_MEM_ALONE"),
            "upstream_policy_blob": git(canonical, "hash-object", "tools/batch_lib.sh"),
            "prior_resource_receipt": env["W844_PRIOR_RESOURCE_BLOB"],
            "worker_capacity_mib": (results / "memory-before.txt").read_text(),
        })
    command = [
        "bash", "tools/batch_check.sh", "commit", str(work),
        prepared["context_label"], prepared["candidate_commit"],
    ]
    write_json(results / "command.json", {
        "cwd": str(canonical), "argv": command,
        "env": {name: env[name] for name in ("WS", "BC", "OMA_FC", "ELAN_HOME", "CHECK_MEM")},
        "scope": ("Original canonical solo retry of a documented shared-cap kill." if solo else
                  "Unchanged canonical commit-mode sandbox with its ordinary per-file check limits."),
    })
    started = datetime.now(timezone.utc).isoformat()
    with (results / "batch.stdout.txt").open("w") as out, \
            (results / "batch.stderr.txt").open("w") as err:
        process = subprocess.Popen(command, cwd=canonical, env=env, stdout=out, stderr=err)
        with (results / "lean-memory.jsonl").open("w") as samples:
            while process.poll() is None:
                rows = []
                for proc in Path("/proc").glob("[0-9]*"):
                    try:
                        name = (proc / "comm").read_text().strip()
                        if name not in {"lean", "lake"}:
                            continue
                        fields = dict(line.split(":", 1) for line in (proc / "status").read_text().splitlines())
                        cg = (proc / "cgroup").read_text().strip()
                        scope = Path("/sys/fs/cgroup") / cg.split("::", 1)[-1].lstrip("/")
                        rows.append({"pid": proc.name, "name": name, "rss": fields.get("VmRSS","").strip(),
                                     "anon": fields.get("RssAnon","").strip(), "threads": fields.get("Threads","").strip(),
                                     "cgroup": cg, "limit": (scope / "memory.max").read_text().strip(),
                                     "current": (scope / "memory.current").read_text().strip()})
                    except (OSError, ValueError):
                        continue
                samples.write(json.dumps({"at": datetime.now(timezone.utc).isoformat(), "processes": rows}) + "\n")
                samples.flush()
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    pass
    for name in ("verdict.json", "sandbox.log", "lint.log", "lint.json", "diff.txt", "file"):
        path = work / name
        if path.exists():
            (results / name).write_bytes(path.read_bytes())
    for name in ("cap.ok", "cap.no"):
        if (batch / name).exists():
            (results / name).write_bytes((batch / name).read_bytes())
    verdict_path = results / "verdict.json"
    verdict = json.loads(verdict_path.read_text()) if verdict_path.exists() else {
        "verdict": "fault", "reason": "canonical batch process returned without a verdict",
        "origin": "worker observation; the stock verdict file is absent",
    }
    accepted = process.returncode == 0 and verdict.get("verdict") == "accepted"
    write_json(results / "outcomes.json", [{
        "file": prepared["target"], "exit": process.returncode,
        "started_at": started, "finished_at": datetime.now(timezone.utc).isoformat(),
        "verdict": verdict,
    }])
    (results / "check.exit").write_text("0\n" if accepted else "1\n")
    print(json.dumps({"target": prepared["target"], "process_exit": process.returncode,
                      "verdict": verdict.get("verdict"), "reason": verdict.get("reason")}), flush=True)
    raise SystemExit(0 if accepted else 1)


def save(workspace, phase="finished"):
    results = workspace / "results"
    files = {
        path.name: path.read_text()
        for path in results.iterdir()
        if path.is_file() and path.name != "cache.log"
    }
    mode = os.environ["MODE"]
    receipt = {
        "verified_at": datetime.now(timezone.utc).isoformat(),
        "worker_commit": os.environ["GITHUB_SHA"], "mode": mode,
        "base": os.environ["BASE"], "formal_conjectures": os.environ["FCPIN"],
        "mathlib": os.environ["MATHPIN"], "target": os.environ["PROOF"],
        "workflow_run": os.environ["GITHUB_RUN_ID"],
        "workflow_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "phase": phase, "files": files,
    }
    data = (json.dumps(receipt, ensure_ascii=False, indent=2) + "\n").encode()
    path = (SOURCE_ROOT + "/bounded/verification/" + os.environ["GITHUB_RUN_ID"] +
            "-" + os.environ["GITHUB_RUN_ATTEMPT"] + "-" + mode +
            ("" if phase == "finished" else "-" + phase) + ".json")
    endpoint = "repos/" + os.environ["GITHUB_REPOSITORY"] + "/contents/" + path
    body = {
        "branch": "research/math-fleet/w844",
        "message": "A247824 H4: preserve official bounded " + mode + " checker evidence",
        "content": base64.b64encode(data).decode(),
    }
    for attempt in range(4):
        result = subprocess.run(
            ["gh", "api", "--method", "PUT", endpoint, "--input", "-"],
            input=json.dumps(body), text=True, capture_output=True
        )
        if result.returncode == 0:
            return
        existing = subprocess.run(
            ["gh", "api", endpoint + "?ref=research/math-fleet/w844"],
            capture_output=True, text=True
        )
        if existing.returncode == 0:
            stored = json.loads(existing.stdout)
            if base64.b64decode(stored.get("content", "")) == data:
                return
            raise RuntimeError("an existing receipt has different bytes")
        if attempt == 3:
            raise RuntimeError(result.stderr)
        time.sleep(2)


if __name__ == "__main__":
    action, workspace = sys.argv[1:]
    {"stage": stage, "check": check, "save": save,
     "precheck": lambda path: save(path, "precheck")}[action](Path(workspace).resolve())
